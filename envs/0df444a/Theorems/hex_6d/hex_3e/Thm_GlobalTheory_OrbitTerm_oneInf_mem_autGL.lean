-- Prove2me | Theorems.hex_6d.hex_3e.Thm_GlobalTheory_OrbitTerm_oneInf_mem_autGL
-- name    : GlobalTheory.OrbitTerm.oneInf_mem_autGL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:27.547699+00:00
-- url     : https://prove2.me/theorems/6d3eae7d-4d84-5780-8edc-7c9abfeb2992
-- title:
--   Orbit Term: one Inf mem aut GL
-- statement:
--   The Orbit Term construction uses the one Inf mem aut GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L120-L121

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.OrbitTerm.oneInf_mem_autGL (Λ : Submodule (𝓞 E) (Fin j → E)) : oneInf E j ∈ autGL E j Λ := by sorry
