-- Prove2me | Theorems.hex_d2.hex_f7.Thm_GlobalTheory_LatVecPair_exists_normal
-- name    : GlobalTheory.LatVecPair.exists_normal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:47.697194+00:00
-- url     : https://prove2.me/theorems/d2f74d3a-5e7c-599f-85d2-b306763ca8e6
-- title:
--   Lat Vec Pair: exists normal
-- statement:
--   The Lat Vec Pair construction uses the exists normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L233-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L233-L295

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

theorem GlobalTheory.LatVecPair.exists_normal {k : ℕ} (Λ : Submodule (𝓞 E) (Fin (k + 1) → E)) (hΛ : Submodule.IsLattice E Λ)
    (h1 : Pi.single 0 1 ∈ Λ) :
    ∃ (e : (Fin (k + 1) → E) ≃ₗ[E] (Fin (k + 1) → E)) (𝔞 : Ideal (𝓞 E)) (L : Submodule (𝓞 E) (Fin k → E)),
      𝔞 ≠ ⊥ ∧ Submodule.IsLattice E L ∧ e (Pi.single 0 1) = Pi.single 0 1 ∧
      ∀ y, ((∀ t ∈ 𝔞, (t : E) * e y 0 ∈ (algebraMap (𝓞 E) E).range) ∧ Fin.tail (e y) ∈ L) ↔ y ∈ Λ := by sorry
