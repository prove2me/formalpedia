-- Prove2me | Theorems.hex_81.hex_72.Thm_GlobalTheory_FlatTopPower_pairProd_apply
-- name    : GlobalTheory.FlatTopPower.pairProd_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:31.525955+00:00
-- url     : https://prove2.me/theorems/817264e7-508f-4333-8776-d138629db6ee
-- title:
--   Flat Top Power: pair Prod apply
-- statement:
--   The Flat Top Power construction uses the pair Prod apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormWedgePowerVanishes.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormWedgePowerVanishes.lean#L52-L56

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

theorem GlobalTheory.FlatTopPower.pairProd_apply (α : T [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) (v : Fin k × Fin 2 → T) :
    pairProd α k v = ∏ i, α ![v (i, 0), v (i, 1)] := by sorry
