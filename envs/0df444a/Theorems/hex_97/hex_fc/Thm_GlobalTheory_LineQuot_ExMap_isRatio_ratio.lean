-- Prove2me | Theorems.hex_97.hex_fc.Thm_GlobalTheory_LineQuot_ExMap_isRatio_ratio
-- name    : GlobalTheory.LineQuot.ExMap.isRatio_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:00:31.980285+00:00
-- url     : https://prove2.me/theorems/97fc6ce5-33b4-577c-ae60-8eee1e546af4
-- title:
--   Ex Map: is Ratio ratio
-- statement:
--   The Ex Map construction uses the is Ratio ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratingSectionsProjectiveMap.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratingSectionsProjectiveMap.lean#L109-L110

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_6d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratingSectionsProjectiveMap
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
open GlobalTheory.LB (resG_resG resG_self fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover)
open GlobalTheory GlobalTheory.LineQuot GlobalTheory.LineQuot.ExMap
variable {T : Scheme.{0}} {L Q : T.Modules}
variable {N : ℕ} (hL : IsVB L 1) (s : Fin (N + 1) → (L ⟶ Q))

theorem GlobalTheory.LineQuot.ExMap.isRatio_ratio (i j : Fin (N + 1)) : IsRatio (s i) (s j) (good (s i)) (ratio hL s i j) := by sorry
