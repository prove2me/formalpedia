-- Prove2me | Theorems.hex_d6.hex_0d.Thm_Formalism_MainNotions_BridgeUnipRad_emb_star
-- name    : Formalism.MainNotions.BridgeUnipRad.emb_star
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:18:12.130884+00:00
-- url     : https://prove2.me/theorems/d60dfcfc-4f3b-4670-9e06-67096ac405ac
-- title:
--   Bridge Unip Rad: emb star
-- statement:
--   The Bridge Unip Rad construction uses the emb star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeUnipRad.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeUnipRad.lean#L14-L17

import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Definitions.hex_d5.hex_44.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeUnipRad
open MeasureTheory NumberField Matrix
open Formalism.MainNotions.S
variable (I : AutInst)

theorem Formalism.MainNotions.BridgeUnipRad.emb_star (v : InfinitePlace I.F) (x : I.E) : I.φ v (star x) = starRingEnd ℂ (I.φ v x) := by sorry
