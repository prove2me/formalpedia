-- Prove2me | Theorems.hex_ab.hex_56.Thm_Formalism_MainNotions_N_locsCoverTw_of
-- name    : Formalism.MainNotions.N.locsCoverTw_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:36:38.804908+00:00
-- url     : https://prove2.me/theorems/ab56dcd9-7911-50bd-b3f3-127ea1c717c5
-- title:
--   N: locs Cover Tw of
-- statement:
--   The N construction uses the locs Cover Tw of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocsCoverTw.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocsCoverTw.lean#L11-L12

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N

theorem Formalism.MainNotions.N.locsCoverTw_of (D : Formalism.BasicNotions.D7) (h : D.nd.LocsCover) : LocsCoverTw D := by sorry
