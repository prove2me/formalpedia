-- Prove2me | Theorems.hex_72.hex_a4.Thm_Formalism_MainNotions_J_log_d_le
-- name    : Formalism.MainNotions.J.log_d_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:09:20.547244+00:00
-- url     : https://prove2.me/theorems/72a4a23c-90e9-5b73-a9f5-43372d12efc2
-- title:
--   J: log d le
-- statement:
--   The J construction uses the log d le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L557-L561
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L557-L561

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
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.J.log_d_le (hQD : SizeQD L) : Real.log (D.host.d : ℝ) ≤ L.sc.X'' D.R.n := by sorry
