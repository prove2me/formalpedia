-- Prove2me | Theorems.hex_86.hex_2c.Thm_GlobalTheory_continuous_block_of_continuous_matrix
-- name    : GlobalTheory.continuous_block_of_continuous_matrix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:47.123794+00:00
-- url     : https://prove2.me/theorems/862c156b-6ec1-47b7-88c2-bc3c18212692
-- title:
--   Global Theory: continuous block of continuous matrix
-- statement:
--   The Global Theory construction uses the continuous block of continuous matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDecompositionFractionField.lean#L25-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDecompositionFractionField.lean#L25-L51

import Mathlib
import Definitions.hex_91.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.continuous_block_of_continuous_matrix : ∀ {O Γ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ [TopologicalSpace Γ] {n r t : ℕ} (M : Γ → Matrix (Fin n) (Fin n) O) (P : Γ → Matrix (Fin r) (Fin r) O) (e : (Fin n → FractionRing O) ≃ₗ[FractionRing O] ((Fin r → FractionRing O) × (Fin t → FractionRing O))), Continuous M → (∀ g v, (e (((M g).map (algebraMap O (FractionRing O))).mulVec v)).1 = ((P g).map (algebraMap O (FractionRing O))).mulVec (e v).1) → Continuous P := by sorry
