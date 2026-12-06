-- Prove2me | Theorems.hex_c9.hex_1c.Thm_CompanionTheory_WaveGrid_MomL_ew_sum_le
-- name    : CompanionTheory.WaveGrid.MomL.ew_sum_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:56.723371+00:00
-- url     : https://prove2.me/theorems/c91c2eb0-a2d0-5e90-85ec-a1f086d8d25b
-- title:
--   Mom L: ew sum le
-- statement:
--   The Mom L construction uses the ew sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L439-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L439-L454

import Definitions.hex_29.hex_5a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_BigCellDerivativeExpansionOfIsDSOfCoefOf
import Mathlib
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset CompanionTheory.WaveGrid.Ball
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.MomL
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem CompanionTheory.WaveGrid.MomL.ew_sum_le (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) {ι : Type} (S : Finset ι)
    (Fi : ι → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (co : ι → ℂ) (d : ℂ) (γ : C.LPt)
    (hexp : D.IsLocPt γ (P.r + 1) → 0 < TBB.Gp p γ → d • p.V F γ = ∑ i ∈ S, co i • p.V (Fi i) γ) :
    ‖d‖ ^ 2 * TBB.Ew p (fun _ => 1) F (P.r + 1) [] γ ≤
      (∑ i ∈ S, ‖co i‖) * ∑ i ∈ S, ‖co i‖ * TBB.Ew p (fun _ => 1) (Fi i) (P.r + 1) [] γ := by sorry
