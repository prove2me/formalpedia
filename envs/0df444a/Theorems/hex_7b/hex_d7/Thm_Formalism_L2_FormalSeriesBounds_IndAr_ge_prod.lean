-- Prove2me | Theorems.hex_7b.hex_d7.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_prod
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.ge_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:46:01.803163+00:00
-- url     : https://prove2.me/theorems/7bd7b874-58cc-4807-b2f9-ba3309e56dc4
-- title:
--   Ind Ar: ge prod
-- statement:
--   The Ind Ar construction uses the ge prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L114-L122

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.IndAr.ge_prod {ι : Type} (s : Finset ι) {f : ι → C} (h : ∀ i ∈ s, V.Ge 0 (f i)) : V.Ge 0 (∏ i ∈ s, f i) := by sorry
