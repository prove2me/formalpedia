-- Prove2me | Theorems.hex_62.hex_a8.Thm_QCatCVQC_lemma_15
-- name    : QCatCVQC.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:02.479502+00:00
-- url     : https://prove2.me/theorems/62a82dc6-45d9-5130-bbd2-a64d2231505b
-- title:
--   Lemma 15 — ValEst concentrates on eigenstates
-- statement:
--   For every eigenstate $|\psi\rangle$ of $V$ with eigenvalue $p^*$, $\Pr[|p-p^*|>\epsilon:(p,\rho)\leftarrow\mathsf{ValEst}^V(|\psi\rangle,\epsilon,\delta)]\le\delta$. If $|\phi\rangle=\sum_j\alpha_j|\psi_j\rangle$ for eigenstates with eigenvalues $p_j$ and $\sum_{j:p_j\notin[p^*_1,p^*_2]}|\alpha_j|^2\le\eta$, then
--
--   $$\Pr\big[p\notin[p^*_1-\epsilon,p^*_2+\epsilon]\big]\le\delta+\eta.$$
--
--   Differences from the source:
--   - encoding: ValEst of [CMSZ22] → the procedure recalled in the proof of Lemma 15 (QCatCVQC.Repair_Defs), discarding R and T; reason: the paper's own description; its 'R'' is a typo
--   - reading: eigenstates |ψ_j⟩ with weights |α_j|² → an orthonormal family of eigenvectors; reason: the weights are meaningful only for an orthonormal decomposition
--   - encoding: ε, δ accuracy parameters → 0 < ε ≤ 1, 0 < δ ≤ 1; reason: Lemma 13's ranges
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 79 (PDF 82), Lemma 15

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Lemma 15** (arXiv:2602.09282v2, p. 79, PDF 82). Let `V` be a binary-outcome quantum algorithm and
`ValEst` [CMSZ22]'s probability estimation algorithm. For every eigenstate `|ψ⟩` of `V` with eigenvalue
`p*`, `Pr[|p − p*| > ε : (p, ρ) ← ValEst^V(|ψ⟩, ε, δ)] ≤ δ`. Furthermore, if `|φ⟩ = Σ_j α_j |ψ_j⟩` for
(orthonormal) eigenstates `|ψ_j⟩` with eigenvalues `p_j` and `Σ_{j : p_j ∉ [p*₁, p*₂]} |α_j|² ≤ η`, then
`Pr[p ∉ [p*₁ − ε, p*₂ + ε]] ≤ δ + η`. -/
theorem lemma_15 (V : BinAlg) (hV : V.Valid) (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) :
    (∀ (ψ : Bits V.h → ℂ) (ps : ℝ), IsUnitVec ψ → V.op *ᵥ ψ = (ps : ℂ) • ψ →
      veProb V ε δ (proj ψ) (fun p => ε < |p - ps|) ≤ δ) ∧
    (∀ (J : Type) [Fintype J] [DecidableEq J] (ψs : J → Bits V.h → ℂ) (pj : J → ℝ) (α : J → ℂ),
      OrthonormalFam ψs → (∀ j, V.op *ᵥ ψs j = (pj j : ℂ) • ψs j) → IsUnitVec (∑ j, α j • ψs j) →
      ∀ p₁ p₂ η : ℝ, (∑ j, if pj j < p₁ ∨ p₂ < pj j then ‖α j‖ ^ 2 else 0) ≤ η →
        veProb V ε δ (proj (∑ j, α j • ψs j)) (fun p => p < p₁ - ε ∨ p₂ + ε < p) ≤ δ + η) := by sorry

end QCatCVQC
