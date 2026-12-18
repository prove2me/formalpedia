-- Prove2me | Theorems.hex_cd.hex_a7.Thm_KidneyCore_theorem_3
-- name    : KidneyCore.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:11.460999+00:00
-- url     : https://prove2.me/theorems/cda761e9-866c-5e3d-9b0d-ed6bf9dd3906
-- title:
--   Theorem 3 — logarithmic random pairwise supplementation
-- statement:
--   For fixed $g,p$, one constant $C(g,p)>0$ gives $\mathbb E[d(G)]\le C\log|V|$ in every pairwise random compatibility economy. The probability of the same bound is at least $1-(|V|+2)^{-3}$, hence tends to one as $|V|\to\infty$, and every realization's minimum budget admits a Pareto-optimal supplemented-core exchange.
--
--   Differences from the source:
--   - generalization: $\Pr(d(G)\le C\log|V|)\to1$ → the explicit lower bound $1-(|V|+2)^{-3}$ established by Appendix B.2 and inherited through Theorem 2; reason: it is the source proof's stronger uniform quantitative form of the printed asymptotic clause.
-- source:
--   arXiv:2602.10725v2, Theorem 3

import Definitions.hex_dc.hex_04.Def_KidneyCore_ParetoOptimal
import Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel

namespace KidneyCore

open MeasureTheory

/-- Theorem 3, arXiv:2602.10725v2, p. 15. The asymptotic probability statement is given the
uniform `O(|V|⁻³)` tail established in Appendix B.2. -/
theorem theorem_3 :
    ∀ (g : ℕ) (p : ℝ), 0 < g → 0 < p → p ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω) (d : Ω → ℕ),
          M.HasParameters g p 2 →
          (∀ ω, IsDonorRequirement (M.economyAt ω) (d ω)) →
          Integrable (fun ω => (d ω : ℝ)) M.μ →
          (∫ ω, (d ω : ℝ) ∂M.μ) ≤ C * Real.log (Nat.card V : ℝ) ∧
          M.μ {ω | (d ω : ℝ) ≤ C * Real.log (Nat.card V : ℝ)} ≥
            1 - thirdPowerTail (Nat.card V) ∧
          (∀ ω, HasParetoSupplementedCoreAtMost (M.economyAt ω) (d ω)) := by sorry

end KidneyCore
