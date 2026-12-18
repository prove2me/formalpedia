-- Prove2me | Theorems.hex_a2.hex_25.Thm_QCatCVQC_lemma_1
-- name    : QCatCVQC.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:56.222518+00:00
-- url     : https://prove2.me/theorems/a225442e-2890-5e94-852e-42b72720c2cf
-- title:
--   Lemma 1 (Mixed to Pure)
-- statement:
--   Let $E$ be the accepting effect ($0\le E\le I$) of a binary-outcome measurement $V$, not necessarily projective, and let $\rho$ be a state with $\Pr[\mathrm{Accept}\leftarrow V(\rho)]=\mathrm{Tr}(E\rho)\ge1-\gamma$. Then
--
--   $$\rho=q_{\mathrm{good}}\,\rho_{\mathrm{good}}+q_{\mathrm{bad}}\,\rho_{\mathrm{bad}},$$
--
--   a mixture of two mutually orthogonal states with $q_{\mathrm{bad}}\le\sqrt\gamma$, where $\rho_{\mathrm{good}}$ is a convex combination of pure states $|\psi\rangle$ with $\langle\psi|E|\psi\rangle\ge1-\sqrt\gamma$.
--
--   The lemma turns an acceptance guarantee for a mixed witness into a guarantee for almost all of its pure components; it is used for the completeness of Theorem 11 on mixed reduced inputs.
--
--   Differences from the source:
--   - reading: q_good ρ_good with q_good = 0 (or q_bad = 0) → the state with zero weight is unconstrained; reason: the proof divides by q_good; with zero weight the component is absent
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 15 (PDF 18), Lemma 1

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Lemma 1 (Mixed to Pure)** (arXiv:2602.09282v2, p. 15, PDF 18). Let `V` be a binary-outcome
measurement (not necessarily projective) with accepting effect `E`. Every state `ρ` with
`Pr[Accept ← V(ρ)] ≥ 1 − γ` decomposes as `ρ = q_good ρ_good + q_bad ρ_bad`, a mixture over two
orthogonal mixed states with `q_bad ≤ √γ`, where `ρ_good` is a convex combination of pure states `|ψ⟩`
with `Pr[Accept ← V(|ψ⟩)] ≥ 1 − √γ`. -/
theorem lemma_1 {ι : Type} [Fintype ι] [DecidableEq ι] (E ρ : Matrix ι ι ℂ) (γ : ℝ)
    (hE : IsEffect E) (hρ : IsDensity ρ) (hacc : 1 - γ ≤ accProb E ρ) :
    GoodBadDecomp ρ E (Real.sqrt γ) (1 - Real.sqrt γ) := by sorry

end QCatCVQC
