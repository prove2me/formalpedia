-- Prove2me | Theorems.hex_89.hex_43.Thm_GlobalTheory_UnipKill_exists_real_unit_infinite_order
-- name    : GlobalTheory.UnipKill.exists_real_unit_infinite_order
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:45:52.948335+00:00
-- url     : https://prove2.me/theorems/89430a66-2219-5efa-bb23-42d761acec0c
-- title:
--   Unip Kill: exists real unit infinite order
-- statement:
--   The Unip Kill construction uses the exists real unit infinite order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRealUnitNotRootOfUnity.lean#L9-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRealUnitNotRootOfUnity.lean#L9-L36

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_22.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealUnitNotRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill
open NumberField.Units IsCMField

theorem GlobalTheory.UnipKill.exists_real_unit_infinite_order (E : Type) [Field E] [NumberField E] [IsCMField E]
    (hE : 1 < Module.finrank ℚ E / 2) :
    ∃ u : (𝓞 E)ˣ, cc (u : E) = u ∧ ∀ n : ℕ, 0 < n → (u : E) ^ n ≠ 1 := by sorry
