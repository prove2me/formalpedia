-- Prove2me | Theorems.hex_8e.hex_78.Thm_GlobalTheory_Twist_coord_pullbackHom_app_unit
-- name    : GlobalTheory.Twist.coord_pullbackHom_app_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:34.313463+00:00
-- url     : https://prove2.me/theorems/8e78dff3-aaab-5da1-b5b4-64e0b1bc4d56
-- title:
--   Twist: coord pullback Hom app unit
-- statement:
--   The Twist construction uses the coord pullback Hom app unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L976-L989
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L976-L989

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res le_iSup_inf unitMod homOfLinear isoOfLinear toMod
  resG_g_self resG_cocycle)
open GlobalTheory
open GlobalTheory.Twist
variable {X Y : Scheme.{0}} {F G H : X.Modules} {L M N : LB X}
variable (f : Y ⟶ X)

theorem GlobalTheory.Twist.coord_pullbackHom_app_unit {V : X.Opens} (s : Γ(twist F L, V)) (j : (L.pull f).ι) :
    coord ((pullbackHom F L f).app (f ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (twist F L)).app V s)) j =
    resM ((Scheme.Modules.pullback f).obj F) (LB.pull_inf_le f V j)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app _
        (coord s (j PUnit.unit))) := by sorry
