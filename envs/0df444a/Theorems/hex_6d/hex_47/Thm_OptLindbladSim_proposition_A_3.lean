-- Prove2me | Theorems.hex_6d.hex_47.Thm_OptLindbladSim_proposition_A_3
-- name    : OptLindbladSim.proposition_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:54:12.583017+00:00
-- url     : https://prove2.me/theorems/6d47a9f2-2c56-56e0-9f86-309f0e080a85
-- title:
--   Proposition A.3 — time-dependent polynomial bound ‖F_q(S_11)‖ ≤ (C_0τ/q)^q for the transducer (101)
-- statement:
--   With $C_0=165888e$: let $J$, $T\ge0$, $\alpha_H,\alpha_B>0$, $\delta=T/J$, $\tau=(\alpha_H+\alpha_B^2)T$, and an integer $q\ge1$ with $\alpha\delta\le1/2$, $J\ge8q$, $q\ge C_0\tau$. For all step data $(H_j,B_j,U_{H,j},U_{B,j})$, $j<J$, with each $(U_{H,j},U_{B,j})$ satisfying (98) for $(H_j,B_j)$, the private block $S_{11}$ of the transducer (101) (the same $G$, $\Omega_j=U_{H,j}\oplus U_{B,j}\oplus U_{B,j}^\dagger$ on $\mathcal K_j$) satisfies $\|F_q(S_{11})\|\le(C_0\tau/q)^q$ (197).
--
--   Differences from the source:
--   - generalization: H(t_j), B(t_j) sampled from data satisfying (96) and the time-indexed oracle (97)-(98) → arbitrary step data (H_j, B_j, U_{H,j}, U_{B,j}), j < J, each pair satisfying (98) (H_j Hermitian, ‖H_j‖ ≤ α_H, ‖B_j‖ ≤ α_B follow); reason: the proof (p. 58) uses the oracle assumptions separately for each j; the Lipschitz clause is never used (brief: dropping it is allowed); H_j = H(t_j) is an instance
--   - reading: "there is a universal constant C_0" → C_0 := 165888e (OptLindbladSim.C0), the same constant in Propositions 6.2, 6.4, A.3, Lemma 7.2 and η_q; reason: decision D3: the proof of Proposition 6.2 (p. 58) takes C = 8e and "C_0 ≥ 20736C"; a fixed value implies the printed existence and lets the later items name the same C_0
--   - generalization: H_S = (ℂ²)^{⊗s}, ancilla registers A_H, A_B of qubits with |0⟩ = |0…0⟩ → arbitrary finite index types ι, AH, AB with distinguished basis states oH, oB; reason: the argument never uses the qubit structure; the qubit registers are the instance ι = Bits s, AH = Bits a_H, AB = Bits a_B
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Proposition A.3, p. 58

import Definitions.hex_0d.hex_bb.Def_OptLindbladSim_GlobalTransducer
import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Proposition A.3 (Time-dependent polynomial bound for the private block), arXiv:2609.18757v2,
p. 58: for the transducer (101) built from step data `(H_j, B_j, U_{H,j}, U_{B,j})` at the grid points
`j < J`, each oracle pair satisfying (98), with `δ = T/J`, `τ = αT`: if `αδ ≤ 1/2`, `J ≥ 8q` and
`q ≥ C_0τ` for a positive integer `q`, then `‖F_q(S_11)‖ ≤ (C_0τ/q)^q` (197). -/
theorem proposition_A_3 {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (oH : AH) (oB : AB)
    (T αH αB : ℝ) (hT : 0 ≤ T) (hαH : 0 < αH) (hαB : 0 < αB) (q : ℕ) (hq : 1 ≤ q)
    (hαδ : alphaTot αH αB * (T / J) ≤ 1 / 2) (hJq : 8 * q ≤ J)
    (hqτ : C0 * (alphaTot αH αB * T) ≤ q)
    (Hf : Fin J → Op ι) (Lf : Fin J → Fin m → Op ι) (UHf : Fin J → Op (AH × ι))
    (UBf : Fin J → Op (AB × Lab m × ι))
    (hU : ∀ j : Fin J, IsHermBlockEnc oH αH (UHf j) (Hf j) ∧ IsJumpEnc oB αB (UBf j) (Lf j)) :
    spectral (Polynomial.aeval (blk11 (Stranstd oH oB (T / J) αH αB UHf UBf)) (FPoly q)) ≤
      (C0 * (alphaTot αH αB * T) / q) ^ q := by sorry

end OptLindbladSim
