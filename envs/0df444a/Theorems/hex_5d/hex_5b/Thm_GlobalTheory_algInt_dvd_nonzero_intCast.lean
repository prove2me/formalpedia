-- Prove2me | Theorems.hex_5d.hex_5b.Thm_GlobalTheory_algInt_dvd_nonzero_intCast
-- name    : GlobalTheory.algInt_dvd_nonzero_intCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:50:00.019169+00:00
-- url     : https://prove2.me/theorems/5d5bc34c-8451-5c56-b4f8-b67a06c6cf0a
-- title:
--   Global Theory: alg Int dvd nonzero int Cast
-- statement:
--   The Global Theory construction uses the alg Int dvd nonzero int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntMultipleOfInteger.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntMultipleOfInteger.lean#L7-L11

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_7a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMultipleOfInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory

theorem GlobalTheory.algInt_dvd_nonzero_intCast : ∀ (E : Type) [Field E] [NumberField E] (u : 𝓞 E), u ≠ 0 → ∃ c : ℤ, c ≠ 0 ∧ u ∣ (c : 𝓞 E) := by sorry
