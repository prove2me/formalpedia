-- Prove2me | Theorems.hex_a4.hex_d1.Thm_OptLindbladSim_lemma_6_1
-- name    : OptLindbladSim.lemma_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:18.438982+00:00
-- url     : https://prove2.me/theorems/a4d1729d-5470-533d-804a-2e2f833b1b47
-- title:
--   Lemma 6.1 — LCU of reuse maps: a normalization-Λ projected unitary encoding of Σ_{N≤R} λ_N P_N using at most R calls to S
-- statement:
--   Let $P$, $K$ be finite-dimensional, $\psi\mapsto\psi_0$ an isometry $\mathcal H_S\to P$, $F_N$ ($N\ge1$) unitaries with $F_N|0\rangle=N^{-1/2}\sum_{\ell<N}|\ell\rangle$, $R\ge1$ and real $\lambda_1,\dots,\lambda_R$ with $\Lambda=\sum_{N=1}^R|\lambda_N|>0$. There are a finite register $C$, isometries $\iota_{\rm in}:\mathcal H_S\to\mathcal H_{\rm work}$, $\iota_{\rm out}:P\to\mathcal H_{\rm work}$, $\mathcal H_{\rm work}=\mathbb C^2\otimes(P\oplus K)\otimes\mathbb C^C$, and a circuit $V=A_r(cS)\cdots(cS)A_0$ with $r\le R$ calls and unitary factors $A_i$ chosen before $S$, such that for every unitary $S$ on $P\oplus K$, $(V,\iota_{\rm in},\iota_{\rm out})$ is a normalization-$\Lambda$ projected unitary encoding of $\widetilde W(\lambda)=\sum_{N=1}^R\lambda_NP_N$: $\iota_{\rm out}^\dagger V\iota_{\rm in}=\widetilde W(\lambda)/\Lambda$.
--
--   Differences from the source:
--   - generalization: S the transducer of Proposition 4.1 on H_J ⊕ K, ψ_0 = |0…0⟩ ⊗ ψ → every unitary S on any P ⊕ K and any isometric embedding ψ ↦ ψ_0; one circuit for all S; reason: the LCU construction (pp. 25-26) treats S as a black box; the paper's S and ψ_0 are an instance
--   - reading: "The unitary V uses at most R calls to S", V acting on a Hilbert space H_work → V = A_r (cS) A_{r−1} ⋯ (cS) A_0 with r ≤ R, the A_i unitary and fixed before S, cS = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ S ⊗ I_C, on H_work = ℂ² ⊗ (P ⊕ K) ⊗ ℂ^C for some finite C; reason: the black-box meaning of "calls"; the SELECT of (74) applies S on (|ℓ⟩_M ⊗ H_J) ⊕ K conditioned on ℓ < N (p. 26), which oracle-independent basis changes bring to this controlled form
--   - encoding: P_N of (68) with "a unitary F_N satisfying F_N|0⟩ = N^{−1/2} Σ|ℓ⟩" → reuseP S ψ_0 (F N) for a given family F of such unitaries, quantified before the circuit; reason: P_N depends on F_N only through F_N|0⟩ (68)
--   - encoding: coefficients λ_1, …, λ_R → lam : ℕ → ℝ, used on 1..R; reason: real coefficients as in the proof (sgn λ_N)
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Lemma 6.1, p. 25

import Definitions.hex_c0.hex_6c.Def_OptLindbladSim_Reuse

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Lemma 6.1 (LCU of reuse maps), arXiv:2609.18757v2, p. 25: for `R ≥ 1` and real coefficients
`λ_1, …, λ_R` with `Λ = Σ_N |λ_N| > 0`, there is a circuit with at most `R` calls to `S` (unitary
factors chosen before `S`) and isometries `ι_in`, `ι_out` such that for every unitary `S` the
circuit's unitary `V` is a normalization-`Λ` projected unitary encoding of
`W̃(λ) = Σ_{N=1}^R λ_N P_N`, i.e. `ι_out† V ι_in = W̃(λ)/Λ`. -/
theorem lemma_6_1 {P K ι : Type} [Fintype P] [Fintype K] [Fintype ι] [DecidableEq P]
    [DecidableEq K] [DecidableEq ι] (e0 : Matrix P ι ℂ) (he0 : IsIsometry e0)
    (F : ∀ N : ℕ, Op (Fin N)) (hF : ∀ N : ℕ, 1 ≤ N → IsUniformPrep (F N)) (R : ℕ) (hR : 1 ≤ R)
    (lam : ℕ → ℝ) (hΛ : 0 < ∑ N ∈ Finset.Icc 1 R, |lam N|) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c : SCircuit (P ⊕ K) C)
      (ιin : Matrix (Bool × (P ⊕ K) × C) ι ℂ) (ιout : Matrix (Bool × (P ⊕ K) × C) P ℂ),
      c.calls ≤ R ∧ c.IsUnitaryCircuit ∧
      ∀ S : Op (P ⊕ K), unitary S →
        IsProjUnitaryEnc (c.eval S) ιin ιout (∑ N ∈ Finset.Icc 1 R, |lam N|)
          (∑ N ∈ Finset.Icc 1 R, ((lam N : ℝ) : ℂ) • reuseP S e0 (F N)) := by sorry

end OptLindbladSim
