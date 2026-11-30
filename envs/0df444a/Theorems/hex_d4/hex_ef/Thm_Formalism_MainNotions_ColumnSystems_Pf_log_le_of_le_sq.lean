-- Prove2me | Theorems.hex_d4.hex_ef.Thm_Formalism_MainNotions_ColumnSystems_Pf_log_le_of_le_sq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.log_le_of_le_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:15:18.450365+00:00
-- url     : https://prove2.me/theorems/d4ef46da-13d1-4ada-9b3c-be44b15b458e
-- title:
--   Pf: log le of le sq
-- statement:
--   The Pf construction uses the log le of le sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/LogLeOfLeSq.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/LogLeOfLeSq.lean#L66-L80

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_c5.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LogLeOfLeSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.log_le_of_le_sq {p a d : ℕ} (hp : 1 < p) (ha : 1 ≤ a) (hd : d ≤ a ^ 2) :
    (Nat.log p d : ℝ) ≤ 2 * Real.logb p a := by sorry
