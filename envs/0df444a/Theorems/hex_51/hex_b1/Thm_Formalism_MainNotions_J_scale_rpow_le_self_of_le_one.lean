-- Prove2me | Theorems.hex_51.hex_b1.Thm_Formalism_MainNotions_J_scale_rpow_le_self_of_le_one
-- name    : Formalism.MainNotions.J.scale_rpow_le_self_of_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:06:15.22099+00:00
-- url     : https://prove2.me/theorems/51b1aa86-7b1e-5423-af7b-c52c9a3324fc
-- title:
--   J: scale rpow le self of le one
-- statement:
--   The J construction uses the scale rpow le self of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L494-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L494-L496

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN

theorem Formalism.MainNotions.J.scale_rpow_le_self_of_le_one (s : Scale) {c : ℝ} (hc : c ≤ 1) : s.x ^ c ≤ s.x := by sorry
