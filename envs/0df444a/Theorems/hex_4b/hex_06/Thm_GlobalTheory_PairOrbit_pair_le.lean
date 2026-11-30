-- Prove2me | Theorems.hex_4b.hex_06.Thm_GlobalTheory_PairOrbit_pair_le
-- name    : GlobalTheory.PairOrbit.pair_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:12:48.219981+00:00
-- url     : https://prove2.me/theorems/4b06a495-6174-5e30-be71-1fae242ba944
-- title:
--   Pair Orbit: pair le
-- statement:
--   The Pair Orbit construction uses the pair le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L248-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L248-L268

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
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
open GlobalTheory GlobalTheory.PairOrbit
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
attribute [local instance] GlobalTheory.PairOrbit.countable_GL

theorem GlobalTheory.PairOrbit.pair_le {I J : Type} [Countable I] [Countable J]
    (Λ : I → Submodule (𝓞 E) (Fin j → E)) (x : I → Fin j → E) (D : I → Set (MatInf E j))
    (Λ' : J → Submodule (𝓞 E) (Fin j → E)) (x' : J → Fin j → E) (D' : J → Set (MatInf E j))
    (hD : ∀ i, MeasurableSet (D i)) (hD' : ∀ i, MeasurableSet (D' i))
    (hu : ∀ i i' γ, ∀ g ∈ D i, Carries γ (Λ i) (Λ i') → (γ : Matrix (Fin j) (Fin j) E) *ᵥ x i = x i' →
      emb γ * g ∈ D i' → i = i' ∧ γ = 1)
    (hc : ∀ i, ∀ g ∈ D i, ∃ i' γ, (Carries γ (Λ i) (Λ' i') ∧ (γ : Matrix (Fin j) (Fin j) E) *ᵥ x i = x' i') ∧
      emb γ * g ∈ D' i')
    (F : Submodule ℤ (VecInf E j) → VecInf E j → ENNReal) :
    ∑' i, ∫⁻ g in D i, F (latAt E j (Λ i) g) (vecAt (x i) g) ∂(haarGL E j) ≤
      ∑' i, ∫⁻ g in D' i, F (latAt E j (Λ' i) g) (vecAt (x' i) g) ∂(haarGL E j) := by sorry
