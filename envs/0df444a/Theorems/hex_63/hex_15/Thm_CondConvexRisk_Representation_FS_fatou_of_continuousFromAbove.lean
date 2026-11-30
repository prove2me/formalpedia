-- Prove2me | Theorems.hex_63.hex_15.Thm_CondConvexRisk_Representation_FS_fatou_of_continuousFromAbove
-- name    : CondConvexRisk.Representation.FS.fatou_of_continuousFromAbove
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:34.745642+00:00
-- url     : https://prove2.me/theorems/631548ef-ff8a-5a5c-8442-95ca59051eb3
-- title:
--   Continuity from above implies the Fatou property
-- statement:
--   Let $\rho_0:L^\infty\to\mathbb R$ be a convex risk measure on a probability space $(\Omega,\mathcal F,P)$ that is continuous from above. Let $(Y_n)\subseteq L^\infty$ be uniformly bounded, $|Y_n|\le R$ a.s., and converge $P$-a.s. to a measurable $Y$. If $\rho_0(Y_n)\le c$ for all $n$, then $Y\in L^\infty$ and
--
--   $$\rho_0(Y)\le c.$$
--
--   Equivalently $\rho_0(Y)\le\liminf_n\rho_0(Y_n)$ for bounded a.s. convergent sequences (the Fatou property). The proof applies continuity from above to $Z_k=\sup_{j\ge k}Y_j\searrow Y$ and monotonicity $\rho_0(Z_k)\le\rho_0(Y_k)$.
-- source:
--   Föllmer–Schied, Stochastic Finance (2002), Lemma 4.21 / proof of Theorem 4.26, (b)⇒(c)

import Mathlib
import Definitions.hex_cb.hex_8d.Def_CondConvexRisk_Representation_UncondConvexRisk

open MeasureTheory Filter Topology

namespace CondConvexRisk.Representation.FS

theorem fatou_of_continuousFromAbove {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ₀ : (Ω → ℝ) → ℝ) (hρ₀ : IsConvexRiskMeasure P ρ₀)
    (hcont : IsContinuousFromAbove₀ P ρ₀) (Y : ℕ → Ω → ℝ) (Y' : Ω → ℝ) (R c : ℝ)
    (hY : ∀ n, MemLp (Y n) ⊤ P) (hbd : ∀ n, ∀ᵐ ω ∂P, |Y n ω| ≤ R)
    (hY' : AEStronglyMeasurable Y' P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y' ω)))
    (hc : ∀ n, ρ₀ (Y n) ≤ c) :
    MemLp Y' ⊤ P ∧ ρ₀ Y' ≤ c := by sorry

end CondConvexRisk.Representation.FS
