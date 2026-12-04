-- Prove2me | Theorems.hex_9d.hex_f9.Thm_GlobalTheory_CompanionTheory_PrimeRing_StdChain_no_orthogonal_idempotents
-- name    : GlobalTheory.CompanionTheory.PrimeRing.StdChain.no_orthogonal_idempotents
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:23:05.367083+00:00
-- url     : https://prove2.me/theorems/9df9c15a-7fb3-5479-b31b-60bb33c153d9
-- title:
--   Std Chain: no orthogonal idempotents
-- statement:
--   The Std Chain construction uses the no orthogonal idempotents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NoOrthogonalIdempotents.lean#L138-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NoOrthogonalIdempotents.lean#L138-L163

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_68.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NoOrthogonalIdempotents
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil


set_option autoImplicit false
open CompanionTheory.D.gk.admitted (stdPoly word word_nil word_cons)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimeRing GlobalTheory.CompanionTheory.PrimeRing.StdChain
variable {R : Type} [Ring R]

theorem GlobalTheory.CompanionTheory.PrimeRing.StdChain.no_orthogonal_idempotents : ∀ (R : Type) [Ring R] (A S : Set R) (E : R) (m : ℕ) (q : Fin (m + 1) → R),
    (∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) → S ⊆ A →
    (∀ x ∈ A, ∀ y ∈ A, y ≠ 0 → (∀ s ∈ S, x * s * y = 0) → x = 0) →
    (∀ a : Fin m → R, (∀ i, a i ∈ A) → stdPoly E a = 0) →
    (∀ i, q i ∈ A) → (∀ i, q i ≠ 0) → (∀ i, q i * q i = q i) → (∀ i k, i ≠ k → q i * q k = 0) →
    (∀ i, E * q i = q i) → False := by sorry
