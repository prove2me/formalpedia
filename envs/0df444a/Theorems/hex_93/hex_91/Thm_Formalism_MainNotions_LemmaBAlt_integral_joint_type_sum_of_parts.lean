-- Prove2me | Theorems.hex_93.hex_91.Thm_Formalism_MainNotions_LemmaBAlt_integral_joint_type_sum_of_parts
-- name    : Formalism.MainNotions.LemmaBAlt.integral_joint_type_sum_of_parts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:16:20.710911+00:00
-- url     : https://prove2.me/theorems/939108eb-ee73-58c5-a3ce-d4a01f04d9d8
-- title:
--   Lemma BAlt: integral joint type sum of parts
-- statement:
--   The Lemma BAlt construction uses the integral joint type sum of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSumOfParts.lean#L165-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSumOfParts.lean#L165-L231

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.integral_joint_type_sum_of_parts (D : Formalism.BasicNotions.D7) (h16 : PairedPathIndependence D) (hb : HJb D) (hc : HJc D) : IntegralJointTypeSum D := by sorry
