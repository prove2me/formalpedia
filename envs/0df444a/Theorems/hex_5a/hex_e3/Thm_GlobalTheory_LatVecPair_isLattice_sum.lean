-- Prove2me | Theorems.hex_5a.hex_e3.Thm_GlobalTheory_LatVecPair_isLattice_sum
-- name    : GlobalTheory.LatVecPair.isLattice_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:53.586824+00:00
-- url     : https://prove2.me/theorems/5ae3db12-a3ee-514a-8c25-e21eb5675050
-- title:
--   Lat Vec Pair: is Lattice sum
-- statement:
--   The Lat Vec Pair construction uses the is Lattice sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L176-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L176-L231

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

theorem GlobalTheory.LatVecPair.isLattice_sum {k : ℕ} (𝔞 : Ideal (𝓞 E)) (L : Submodule (𝓞 E) (Fin k → E))
    (Λ : Submodule (𝓞 E) (Fin (k + 1) → E))
    (h : ∀ y, y ∈ Λ ↔ (∀ t ∈ 𝔞, (t : E) * y 0 ∈ (algebraMap (𝓞 E) E).range) ∧ Fin.tail y ∈ L)
    (ha : 𝔞 ≠ ⊥) (hL : Submodule.IsLattice E L) : Submodule.IsLattice E Λ ∧ Pi.single 0 1 ∈ Λ := by sorry
