-- Prove2me | Theorems.hex_59.hex_73.Thm_GlobalTheory_HeckeValues_pullbackPowerSection_chart_transition
-- name    : GlobalTheory.HeckeValues.pullbackPowerSection_chart_transition
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:24:43.361059+00:00
-- url     : https://prove2.me/theorems/59731cac-3818-5e9e-8ebd-5282202a04b5
-- title:
--   Hecke Values: pullback Power Section chart transition
-- statement:
--   The Hecke Values construction uses the pullback Power Section chart transition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeThetaTraceValuesAtComplexPoints.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeThetaTraceValuesAtComplexPoints.lean#L55-L61

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_62.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyLiftsToLatticeMapScalingForms
import Definitions.hex_be.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeThetaTraceValuesAtComplexPoints
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.HeckeEx
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
open GlobalTheory.HkFam (admitted)
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.MoveValues
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeckeValues
variable {X Y Z : Scheme.{0}} {L : LB X}

theorem GlobalTheory.HeckeValues.pullbackPowerSection_chart_transition {f : Y ⟶ X} (s : LB.Sec (LB.LinComb L (fun _ : Fin 1 => f) (fun _ => 1))) (r : Z ⟶ Y) (z : Z)
    {a a' : L.ι} (h : (r ≫ f) z ∈ L.U a) (h' : (r ≫ f) z ∈ L.U a') :
    gs r z (LB.wchart L (fun _ : Fin 1 => f) (fun _ => a)) (s.f (fun _ => a)) =
      (gm (r ≫ f) z (L.U a ⊓ L.U a') (L.g a a')).val *
        gs r z (LB.wchart L (fun _ : Fin 1 => f) (fun _ => a')) (s.f (fun _ => a')) := by sorry
