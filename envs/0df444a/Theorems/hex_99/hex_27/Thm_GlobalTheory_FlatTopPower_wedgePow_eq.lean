-- Prove2me | Theorems.hex_99.hex_27.Thm_GlobalTheory_FlatTopPower_wedgePow_eq
-- name    : GlobalTheory.FlatTopPower.wedgePow_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:05.630803+00:00
-- url     : https://prove2.me/theorems/99276857-5cd0-4b18-8202-ab09fa895c17
-- title:
--   Flat Top Power: wedge Pow eq
-- statement:
--   The Flat Top Power construction uses the wedge Pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormWedgePowerVanishes.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormWedgePowerVanishes.lean#L58-L64

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatTopPower
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem GlobalTheory.FlatTopPower.wedgePow_eq (α : T [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) (v : Fin k × Fin 2 → T) :
    wedgePow α k v = (1 / 2 ^ k) * MultilinearMap.alternatization (pairProd α k) v := by sorry
