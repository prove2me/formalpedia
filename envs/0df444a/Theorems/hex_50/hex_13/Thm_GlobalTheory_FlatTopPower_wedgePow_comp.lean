-- Prove2me | Theorems.hex_50.hex_13.Thm_GlobalTheory_FlatTopPower_wedgePow_comp
-- name    : GlobalTheory.FlatTopPower.wedgePow_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:06.897138+00:00
-- url     : https://prove2.me/theorems/501324d9-7549-4ba6-87dc-a2570b54f1ff
-- title:
--   Flat Top Power: wedge Pow comp
-- statement:
--   The Flat Top Power construction uses the wedge Pow comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormWedgePowerVanishes.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormWedgePowerVanishes.lean#L70-L80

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

theorem GlobalTheory.FlatTopPower.wedgePow_comp {T' : Type*} [NormedAddCommGroup T'] [NormedSpace ℝ T']
    (α : T' [⋀^Fin 2]→L[ℝ] ℝ) (L : T →L[ℝ] T') (k : ℕ) (v : Fin k × Fin 2 → T) :
    wedgePow (α.compContinuousLinearMap L) k v = wedgePow α k (L ∘ v) := by sorry
