-- Prove2me | Theorems.hex_4f.hex_2c.Thm_OptLindbladSim_proposition_6_4
-- name    : OptLindbladSim.proposition_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:59:52.140489+00:00
-- url     : https://prove2.me/theorems/4f2c0270-d64c-511b-a71a-42688ec0f5b2
-- title:
--   Proposition 6.4 — LCU approximation: normalization-2 encoding of W̃_J = Σ_{N≤20q} λ_N P_N with ≤ 20q calls to S, ‖W_J − W̃_J‖ ≤ √τ(C_0τ/q)^q
-- statement:
--   With $C_0=165888e$: let $J$, $t\ge0$, $\alpha_H,\alpha_B>0$, $\delta=t/J$, $\tau=(\alpha_H+\alpha_B^2)t$, and an integer $q\ge1$ with $\alpha\delta\le1/2$, $J\ge8q$, $q\ge C_0\tau$; let $F_N$ be unitaries with $F_N|0\rangle=N^{-1/2}\sum_{\ell<N}|\ell\rangle$ and $\lambda_N$ as in (79), (81). There are a finite register $C$, isometries $\iota_{\rm in},\iota_{\rm out}$ and a circuit with at most $20q$ calls to $S$ (unitary factors fixed before the oracles) such that for every oracle pair satisfying (4)-(5), with $S$ the transducer of Proposition 4.1, $P_N$ its reuse maps and $\widetilde W_J=\sum_{N=1}^{20q}\lambda_NP_N$: the circuit's unitary $V$ gives a normalization-2 projected unitary encoding $(V,\iota_{\rm in},\iota_{\rm out})$ of $\widetilde W_J$, and $\|W_J-\widetilde W_J\|\le\sqrt\tau(C_0\tau/q)^q$ (83).
--
--   Differences from the source:
--   - reading: "there is a universal constant C_0" → C_0 := 165888e (OptLindbladSim.C0), the same constant in Propositions 6.2, 6.4, A.3, Lemma 7.2 and η_q; reason: decision D3: the proof of Proposition 6.2 (p. 58) takes C = 8e and "C_0 ≥ 20736C"; a fixed value implies the printed existence and lets the later items name the same C_0
--   - generalization: H_S = (ℂ²)^{⊗s}, ancilla registers A_H, A_B of qubits with |0⟩ = |0…0⟩ → arbitrary finite index types ι, AH, AB with distinguished basis states oH, oB; reason: the argument never uses the qubit structure; the qubit registers are the instance ι = Bits s, AH = Bits a_H, AB = Bits a_B
--   - reading: "The unitary V uses at most 20q calls to S" → V = A_r (cS) ⋯ (cS) A_0 with r ≤ 20q, the A_i unitary and fixed before the oracles (as in Lemma 6.1); reason: the black-box meaning of "calls"; the circuit is uniform in the oracles as in the proof (Lemma 6.1 with R = 20q)
--   - encoding: P_N for "a unitary F_N" → reuseP with a given family of such unitaries; reason: P_N depends on F_N only through F_N|0⟩
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Proposition 6.4, p. 28

import Definitions.hex_c0.hex_6c.Def_OptLindbladSim_Reuse
import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Proposition 6.4 (LCU approximation of `W_J`), arXiv:2609.18757v2, p. 28: for `q ≥ 1` with
`αδ ≤ 1/2`, `J ≥ 8q` and `q ≥ C_0τ` (`δ = t/J`, `τ = αt`), and `λ_N` of (79), (81), there are a circuit
with at most `20q` calls to `S` (unitary factors chosen before the oracles) and isometries
`ι_in`, `ι_out` such that for every oracle pair satisfying (4)-(5), with `S` the transducer of
Proposition 4.1 and `W̃_J = Σ_{N=1}^{20q} λ_N P_N`, the circuit's unitary `V` is a
normalization-2 projected unitary encoding of `W̃_J` and `‖W_J − W̃_J‖ ≤ √τ (C_0τ/q)^q` (83). -/
theorem proposition_6_4 {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (oH : AH) (oB : AB)
    (t αH αB : ℝ) (ht : 0 ≤ t) (hαH : 0 < αH) (hαB : 0 < αB) (q : ℕ) (hq : 1 ≤ q)
    (hαδ : alphaTot αH αB * (t / J) ≤ 1 / 2) (hJq : 8 * q ≤ J)
    (hqτ : C0 * (alphaTot αH αB * t) ≤ q)
    (F : ∀ N : ℕ, Op (Fin N)) (hF : ∀ N : ℕ, 1 ≤ N → IsUniformPrep (F N)) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c : SCircuit (Glob J m AH AB ι) C)
      (ιin : Matrix (Bool × Glob J m AH AB ι × C) ι ℂ)
      (ιout : Matrix (Bool × Glob J m AH AB ι × C) (Pub J m ι) ℂ),
      c.calls ≤ 20 * q ∧ c.IsUnitaryCircuit ∧
      ∀ (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)),
        IsHermBlockEnc oH αH UH H → IsJumpEnc oB αB UB L →
        IsProjUnitaryEnc (c.eval (Strans J oH oB (t / J) αH αB UH UB)) ιin ιout 2
            (∑ N ∈ Finset.Icc 1 (20 * q), ((lamCoef q N : ℝ) : ℂ) •
              reuseP (Strans J oH oB (t / J) αH αB UH UB) embed0 (F N)) ∧
          spectral (WJ J (t / J) H L -
            ∑ N ∈ Finset.Icc 1 (20 * q), ((lamCoef q N : ℝ) : ℂ) •
              reuseP (Strans J oH oB (t / J) αH αB UH UB) embed0 (F N)) ≤
            etaQ (alphaTot αH αB * t) q := by sorry

end OptLindbladSim
