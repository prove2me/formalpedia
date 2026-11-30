-- Prove2me | Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
-- name    : Formalism.MainNotions.FamCore.exists_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:27:06.912049+00:00
-- url     : https://prove2.me/theorems/7becd6dd-0cd7-5604-9b1b-6fb2b9e8aae9
-- title:
--   Fam Core: exists pt
-- statement:
--   The Fam Core construction uses the exists pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L138-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L138-L142

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.FamCore.exists_pt {eps : ℝ} (Fm : FamCore eps) (y : ℝ) : ∃ x, y ≤ x ∧ Fm.x1 < x ∧ x ∈ Fm.Win ∧ Nonempty (Fm.Ix x) := by sorry
