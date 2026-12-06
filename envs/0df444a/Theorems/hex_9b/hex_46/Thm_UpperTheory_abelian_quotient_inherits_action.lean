-- Prove2me | Theorems.hex_9b.hex_46.Thm_UpperTheory_abelian_quotient_inherits_action
-- name    : UpperTheory.abelian_quotient_inherits_action
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:52:46.716663+00:00
-- url     : https://prove2.me/theorems/9b460ebe-0700-57f0-8130-ed48ae425104
-- title:
--   Upper Theory: abelian quotient inherits action
-- statement:
--   The Upper Theory construction uses the abelian quotient inherits action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AbelianQuotientInheritsAction.lean#L34-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AbelianQuotientInheritsAction.lean#L34-L75

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_90.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_AbelianQuotientInheritsAction
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart

theorem UpperTheory.abelian_quotient_inherits_action :
    ∀ (O : Type) [CommRing O] (c : O →+* O) (C : Scheme.{0}) [IsIntegral C] (G B : Over C) [GrpObj G] [GrpObj B],
        IsSemiAbelian G → IsSemiAbelian B → ∀ (i : OAct O G) (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
        (u : splitTorus C X ⟶ G) (q : G ⟶ B), IsMonHom u → IsKer u q → TorPol c i u (genPt C) →
        ∃ i' : OAct O B, (∀ a, i.act a ≫ q = q ≫ i'.act a) ∧ AbGen c i' := by sorry
