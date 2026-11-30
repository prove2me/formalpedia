-- Prove2me | Theorems.hex_55.hex_a0.Thm_GlobalTheory_LatVecPair_exists_ideal_inv
-- name    : GlobalTheory.LatVecPair.exists_ideal_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:46.323155+00:00
-- url     : https://prove2.me/theorems/55a03892-85b1-54e6-9d6a-b8161bcd27f7
-- title:
--   Lat Vec Pair: exists ideal inv
-- statement:
--   The Lat Vec Pair construction uses the exists ideal inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L33-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L33-L61

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LatVecPair.exists_ideal_inv (𝔠 : Submodule (𝓞 E) E) (hfg : 𝔠.FG) (h1 : (1 : E) ∈ 𝔠) :
    ∃ 𝔞 : Ideal (𝓞 E), 𝔞 ≠ ⊥ ∧ ∀ c : E, (∀ t ∈ 𝔞, (t : E) * c ∈ (algebraMap (𝓞 E) E).range) ↔ c ∈ 𝔠 := by sorry
