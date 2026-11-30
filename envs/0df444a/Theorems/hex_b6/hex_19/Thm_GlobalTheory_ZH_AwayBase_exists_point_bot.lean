-- Prove2me | Theorems.hex_b6.hex_19.Thm_GlobalTheory_ZH_AwayBase_exists_point_bot
-- name    : GlobalTheory.ZH.AwayBase.exists_point_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:13:52.37828+00:00
-- url     : https://prove2.me/theorems/b619a661-0ae6-5c97-ae3c-67b9ed1218f3
-- title:
--   Away Base: exists point bot
-- statement:
--   The Away Base construction uses the exists point bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L828-L832
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L828-L832

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open NumberField
variable (K : Type) [Field K] [NumberField K] (n : ℕ)

theorem GlobalTheory.ZH.AwayBase.exists_point_bot [NeZero n] (p : ℕ) [Fact p.Prime] (hp : p.Coprime n) :
    ∃ y : (⊥ : Subalgebra (AwayBase K n) (FractionRing (AwayBase K n))) →+* PadicAlgCl p,
      ∀ a, ‖y (algebraMap (AwayBase K n) _ a)‖ ≤ 1 := by sorry
