-- Prove2me | Theorems.hex_79.hex_3b.Thm_GlobalTheory_LatVecPair_isLattice_map
-- name    : GlobalTheory.LatVecPair.isLattice_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:50:09.081063+00:00
-- url     : https://prove2.me/theorems/793b7857-934a-5bfd-a3d6-f6fb08593043
-- title:
--   Lat Vec Pair: is Lattice map
-- statement:
--   The Lat Vec Pair construction uses the is Lattice map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L150-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L150-L156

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

theorem GlobalTheory.LatVecPair.isLattice_map {n m : ℕ} (Λ : Submodule (𝓞 E) (Fin n → E)) (hΛ : Submodule.IsLattice E Λ)
    (f : (Fin n → E) →ₗ[E] (Fin m → E)) (hf : Function.Surjective f) :
    Submodule.IsLattice E (Λ.map (f.restrictScalars (𝓞 E))) := by sorry
