-- Prove2me | Theorems.hex_c7.hex_37.Thm_GlobalTheory_points_separate_localization_away
-- name    : GlobalTheory.points_separate_localization_away
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:46:09.227589+00:00
-- url     : https://prove2.me/theorems/c7378c8d-2e47-428a-bf7a-69f10d513896
-- title:
--   Global Theory: points separate localization away
-- statement:
--   The Global Theory construction uses the points separate localization away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgHomLocalizationAwayVanish.lean#L6-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgHomLocalizationAwayVanish.lean#L6-L34

import Mathlib
import Definitions.hex_8b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgHomLocalizationAwayVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.points_separate_localization_away (R K C : Type) [CommRing R] [Field K] [Algebra R K]
    [CommRing C] [Algebra R C] (h : ∀ a : C, (∀ ψ : C →ₐ[R] K, ψ a = 0) → a = 0)
    (e : C) (y : Localization.Away e)
    (hy : ∀ χ : Localization.Away e →ₐ[R] K, χ y = 0) : y = 0 := by sorry
