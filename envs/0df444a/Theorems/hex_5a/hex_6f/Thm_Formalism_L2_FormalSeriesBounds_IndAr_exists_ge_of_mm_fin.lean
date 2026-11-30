-- Prove2me | Theorems.hex_5a.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_IndAr_exists_ge_of_mm_fin
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.exists_ge_of_mm_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:38:43.58489+00:00
-- url     : https://prove2.me/theorems/5a6fadf8-b49d-53d9-9935-18160af0b67b
-- title:
--   Ind Ar: exists ge of mm fin
-- statement:
--   The Ind Ar construction uses the exists ge of mm fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L187-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L187-L193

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

theorem Formalism.L2.FormalSeriesBounds.IndAr.exists_ge_of_mm_fin {ι : Type} [Fintype ι] (f : ι → C) (h : ∀ i, V.MM (f i)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, V.Ge δ (f i) := by sorry
