-- Prove2me | Theorems.hex_d6.hex_9e.Thm_GlobalTheory_LatVecPair_exists_GL_of_equiv
-- name    : GlobalTheory.LatVecPair.exists_GL_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:31.275862+00:00
-- url     : https://prove2.me/theorems/d69e8acb-48c5-53d8-9aeb-cc04f23c533b
-- title:
--   Lat Vec Pair: exists GL of equiv
-- statement:
--   The Lat Vec Pair construction uses the exists GL of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L64-L72

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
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
omit [NumberField E]

theorem GlobalTheory.LatVecPair.exists_GL_of_equiv {n : ℕ} (e : (Fin n → E) ≃ₗ[E] (Fin n → E)) :
    ∃ γ : GL (Fin n) E, ∀ y, (γ : Matrix (Fin n) (Fin n) E) *ᵥ y = e y := by sorry
