-- Prove2me | Theorems.hex_6c.hex_97.Thm_Formalism_MainNotions_ColumnSystems_Pf_rot_bij
-- name    : Formalism.MainNotions.ColumnSystems.Pf.rot_bij
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:57:23.244644+00:00
-- url     : https://prove2.me/theorems/6c9770c8-7080-45df-80ac-ae620835bc6a
-- title:
--   Pf: rot bij
-- statement:
--   The Pf construction uses the rot bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/OtherStart.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/OtherStart.lean#L33-L33

import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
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
variable {n' : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.rot_bij (n : ℕ) : Function.Bijective (rot n) := by sorry
