-- Prove2me | Theorems.hex_af.hex_ae.Thm_GlobalTheory_RiemIndep_riemann_dual_form_indep
-- name    : GlobalTheory.RiemIndep.riemann_dual_form_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:05:32.464597+00:00
-- url     : https://prove2.me/theorems/afaee500-c58f-5da7-b3c8-318e1ea38cc9
-- title:
--   Riem Indep: riemann dual form indep
-- statement:
--   The Riem Indep construction uses the riemann dual form indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDualFormIndep.lean#L189-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannDualFormIndep.lean#L189-L234

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomLift
import Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDualFormIndep
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open MonoidalCategory CartesianMonoidalCategory MonObj Limits
open scoped CategoryTheory.Obj
open GlobalTheory.CechPic (Pic cls lam)
noncomputable section
open GlobalTheory GlobalTheory.RiemIndep
open Matrix HermFrame

theorem GlobalTheory.RiemIndep.riemann_dual_form_indep : ∀ (S : Scheme.{0}) (P : PPAS S) (y : Sp ℂ ⟶ S) (d d' : P.RiemannData y)
    (W : P.A.left.Opens) (f f' : Γ(P.A.left, W)), ⊤ ≤ (y ≫ LieVB.unitSec P.A) ⁻¹ᵁ W →
    HermFrame.form (HermFrame.dualGram d.H) (d.cov W f) (d.cov W f') =
      HermFrame.form (HermFrame.dualGram d'.H) (d'.cov W f) (d'.cov W f') := by sorry
