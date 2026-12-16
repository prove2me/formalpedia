-- Prove2me | Theorems.hex_b4.hex_1b.Thm_GlobalTheory_UnipKill_char_eq_one_of_sq_eq_zero
-- name    : GlobalTheory.UnipKill.char_eq_one_of_sq_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:06:08.389568+00:00
-- url     : https://prove2.me/theorems/b41bde26-439d-596c-81d7-dd90f6aab8f1
-- title:
--   Unip Kill: char eq one of sq eq zero
-- statement:
--   The Unip Kill construction uses the char eq one of sq eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTrivialOnUnipotent.lean#L13-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTrivialOnUnipotent.lean#L13-L51

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_8b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SkewEqSumRankOneIsotropicStatement
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumRankOneIntegralRescalingStatement
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTrivialOnIntegralTransvectionsStatement
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTrivialOnSumTransvectionsStatement
import Definitions.hex_b9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTrivialOnUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
open ReciprocityTheory.ChartRestriction.G.FD NumberField

theorem GlobalTheory.UnipKill.char_eq_one_of_sq_eq_zero : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N), 1 < Module.finrank ℚ E / 2 → ∀ (φ : X.Γ →* Multiplicative ℝ) (γ : X.Γ), (((γ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) - 1) ^ 2 = 0 → φ γ = 1 := by sorry
