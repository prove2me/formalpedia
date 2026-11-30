-- Prove2me | Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
-- name    : Formalism.MainNotions.FamCore.one_le_J
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:09:52.472529+00:00
-- url     : https://prove2.me/theorems/bf2fc4ae-5459-4178-9f01-ab075f5db5c0
-- title:
--   Fam Core: one le J
-- statement:
--   The Fam Core construction uses the one le J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L144-L147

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

theorem Formalism.MainNotions.FamCore.one_le_J {eps : ℝ} (Fm : FamCore eps) : 1 ≤ Fm.J := by sorry
