-- Prove2me | Theorems.hex_73.hex_7c.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mulVec_bvec
-- name    : Formalism.MainNotions.S.Pv.Mom.twTi_mulVec_bvec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:40:14.48979+00:00
-- url     : https://prove2.me/theorems/737c6750-0cc4-5471-abeb-d17bd0c19176
-- title:
--   Mom: tw Ti mul Vec bvec
-- statement:
--   The Mom construction uses the tw Ti mul Vec bvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTw.lean#L180-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTw.lean#L180-L186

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

theorem Formalism.MainNotions.S.Pv.Mom.twTi_mulVec_bvec (i : Fin (2 * r + k + 1)) : twTi k r *ᵥ bvec i = star (twD k r i) • bvec i := by sorry
