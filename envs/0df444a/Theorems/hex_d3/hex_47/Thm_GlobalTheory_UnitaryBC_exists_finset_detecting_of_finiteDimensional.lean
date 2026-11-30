-- Prove2me | Theorems.hex_d3.hex_47.Thm_GlobalTheory_UnitaryBC_exists_finset_detecting_of_finiteDimensional
-- name    : GlobalTheory.UnitaryBC.exists_finset_detecting_of_finiteDimensional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:11:45.224998+00:00
-- url     : https://prove2.me/theorems/d34777ad-252a-4820-8a86-62236c9d7ce4
-- title:
--   Unitary BC: exists finset detecting of finite Dimensional
-- statement:
--   The Unitary BC construction uses the exists finset detecting of finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemOfFiniteDimensionalSpanRightTranslates.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemOfFiniteDimensionalSpanRightTranslates.lean#L8-L17

import Mathlib
import Definitions.hex_71.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinitePointsDetect
import Definitions.hex_4f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemOfFiniteDimensionalSpanRightTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnitaryBC

theorem GlobalTheory.UnitaryBC.exists_finset_detecting_of_finiteDimensional {X : Type} (W : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ W] :
    ∃ s : Finset X, ∀ v : W, (∀ x ∈ s, (v : X → ℂ) x = 0) → v = 0 := by sorry
