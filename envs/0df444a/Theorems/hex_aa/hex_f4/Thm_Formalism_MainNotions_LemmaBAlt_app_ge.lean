-- Prove2me | Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_LemmaBAlt_app_ge
-- name    : Formalism.MainNotions.LemmaBAlt.app_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:50:13.375056+00:00
-- url     : https://prove2.me/theorems/aaf4dac8-f6c7-5897-9885-78eae87f04a5
-- title:
--   Lemma BAlt: app ge
-- statement:
--   The Lemma BAlt construction uses the app ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L15-L20

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.app_ge {r K : ℕ} (u : Fin r → ℤ) (v : Fin K → ℤ) (x : Fin (r + K)) (h : r ≤ x.val) :
    Fin.append u v x = v ⟨x.val - r, by omega⟩ := by sorry
