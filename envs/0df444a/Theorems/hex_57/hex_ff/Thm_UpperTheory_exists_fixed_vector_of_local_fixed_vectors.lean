-- Prove2me | Theorems.hex_57.hex_ff.Thm_UpperTheory_exists_fixed_vector_of_local_fixed_vectors
-- name    : UpperTheory.exists_fixed_vector_of_local_fixed_vectors
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:04:35.4337+00:00
-- url     : https://prove2.me/theorems/57ff6da6-aef1-5160-89d9-db397d3b9083
-- title:
--   Upper Theory: exists fixed vector of local fixed vectors
-- statement:
--   The Upper Theory construction uses the exists fixed vector of local fixed vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsFixedVectorOfLocalFixedVectors.lean#L8-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsFixedVectorOfLocalFixedVectors.lean#L8-L62

import Mathlib
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_8c.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedVectorInLocallyStableSubspace
import Definitions.hex_6c.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteAdelicUnitaryMemNhdsOneOfTrivialAtPlaces
import Definitions.hex_2c.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedVectorOfLocalFixedVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.BasicNotions
open scoped TensorProduct

theorem UpperTheory.exists_fixed_vector_of_local_fixed_vectors :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (σ : Submodule ℂ (UA E n → ℂ)), IsAutRepU σ → ∀ K : Subgroup (UA E n), K ≤ finU E n → (∀ w, ∀ k ∈ K, GlobalTheory.DefU.LocRet.ret0 w n k ∈ K) → ∀ T : Set (HeightOneSpectrum (𝓞 E)), T.Finite → (∀ k ∈ K, ∀ u ∉ T, cLoc u k ∈ GlobalTheory.LFun.KGL u n) → (∀ w, ∃ φ ∈ σ, φ ≠ 0 ∧ ∀ k ∈ K, k ∈ locU n w → RU E n k φ = φ) → ∃ φ ∈ σ, φ ≠ 0 ∧ ∀ k ∈ K, RU E n k φ = φ := by sorry
