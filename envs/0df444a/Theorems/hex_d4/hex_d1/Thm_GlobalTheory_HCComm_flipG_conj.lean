-- Prove2me | Theorems.hex_d4.hex_d1.Thm_GlobalTheory_HCComm_flipG_conj
-- name    : GlobalTheory.HCComm.flipG_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:39:16.858707+00:00
-- url     : https://prove2.me/theorems/d4d1f97b-7b38-4fba-b022-d3b2638a2211
-- title:
--   HCComm: flip G conj
-- statement:
--   The HCComm construction uses the flip G conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlipSimilar.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlipSimilar.lean#L78-L84

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_a1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlipSimilar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCComm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.HCComm.flipG_conj {n : ℕ} (x : Gn g n) : ∃ p : Gn g n, flipG x = p * x * p⁻¹ := by sorry
