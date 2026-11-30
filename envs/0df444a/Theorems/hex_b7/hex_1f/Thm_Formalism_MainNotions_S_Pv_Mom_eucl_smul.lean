-- Prove2me | Theorems.hex_b7.hex_1f.Thm_Formalism_MainNotions_S_Pv_Mom_eucl_smul
-- name    : Formalism.MainNotions.S.Pv.Mom.eucl_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:40:06.595302+00:00
-- url     : https://prove2.me/theorems/b71f17ea-7021-55b4-9164-7874c3ca6172
-- title:
--   Mom: eucl smul
-- statement:
--   The Mom construction uses the eucl smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTw.lean#L234-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTw.lean#L234-L238

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.Mom.eucl_smul (s : ℂ) (v : Fin (2 * r + k + 1) → ℂ) : Formalism.MainNotions.S.eucl (s • v) = ‖s‖ * Formalism.MainNotions.S.eucl v := by sorry
