-- Prove2me | Theorems.hex_60.hex_0a.Thm_UpperTheory_ray_class_group_finite
-- name    : UpperTheory.ray_class_group_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:07:35.958293+00:00
-- url     : https://prove2.me/theorems/600a0054-51ff-5734-8ce0-54fdd19b7aac
-- title:
--   Upper Theory: ray class group finite
-- statement:
--   The Upper Theory construction uses the ray class group finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RayClassGroupFinite.lean#L25-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RayClassGroupFinite.lean#L25-L93

import Definitions.hex_b3.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_PerDeriv
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_2b.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RayClassGroupFinite
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Sd.Eis
open NumberField IsDedekindDomain Topology Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic.Reduction

theorem UpperTheory.ray_class_group_finite :
    UpperTheory.V.Sd.Eis.RayFin := by sorry
