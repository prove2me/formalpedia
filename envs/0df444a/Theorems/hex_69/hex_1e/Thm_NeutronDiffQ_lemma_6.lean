-- Prove2me | Theorems.hex_69.hex_1e.Thm_NeutronDiffQ_lemma_6
-- name    : NeutronDiffQ.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:53.722682+00:00
-- url     : https://prove2.me/theorems/691e97de-47df-5ef6-8e20-8fcd2b47d0e9
-- title:
--   Lemma 6 — the largest $\gamma$ with $\gamma\le kD(x)\le\gamma^{-1}$ is $\sqrt{D_{\min}/D_{\max}}$
-- statement:
--   Let $D$ be the diffusion coefficient of Problem 1 with minimum and maximum values $D_{\min}$, $D_{\max}$ on $\Omega=[0,1]^3$. Then the largest $\gamma>0$ for which some constant $k$ satisfies
--   $$\gamma\le k\,D(x)\le\gamma^{-1}\qquad\text{for all }x\in\Omega$$
--   is $\gamma=\sqrt{D_{\min}/D_{\max}}$.
--
--   This $\gamma$ is the contrast parameter that controls the regularity of the eigenfunctions and hence all convergence rates of the mission.
--
--   Differences from the source:
--   - encoding: the largest value γ → the greatest element of the set of γ > 0 with the property; reason: γ⁻¹ is only meaningful for γ ≠ 0, and the paper's γ is positive
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 6, p. 17

import Mathlib
import Definitions.hex_d5.hex_fe.Def_NeutronDiffQ_Data

open MeasureTheory

namespace NeutronDiffQ

/-- **Lemma 6** (arXiv:2604.05098v2, p. 17). The largest `γ > 0` such that
`γ ≤ k D(x) ≤ γ⁻¹` for all `x ∈ Ω` and some constant `k` is `√(Dmin/Dmax)`. -/
theorem lemma_6 (data : NeutronData) :
    IsGreatest {γ : ℝ | 0 < γ ∧ ∃ k : ℝ, ∀ x ∈ closedCube, γ ≤ k * data.D x ∧ k * data.D x ≤ γ⁻¹}
      (Real.sqrt (data.Dmin / data.Dmax)) := by sorry

end NeutronDiffQ
