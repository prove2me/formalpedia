-- Prove2me | Theorems.hex_78.hex_ba.Thm_GlobalTheory_TruncDiag_diagWith_trunc
-- name    : GlobalTheory.TruncDiag.diagWith_trunc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:49:51.733641+00:00
-- url     : https://prove2.me/theorems/78ba3036-299c-4648-af8a-61d0222934c0
-- title:
--   Trunc Diag: diag With trunc
-- statement:
--   The Trunc Diag construction uses the diag With trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L219-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L219-L353

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.SenLines GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory GlobalTheory.TruncDiag

theorem GlobalTheory.TruncDiag.diagWith_trunc : ∀ {O F P : Type} [CommRing O] [Field F] [Algebra O F] [AddCommGroup P] [Module O P] (P' : Submodule O P) (r m : ℕ) (θ : (Fin r → O⟦X⟧) ≃ₗ[O] P) (Λ : O⟦X⟧ →ₐ[O] F⟦X⟧) (η p : F⟦X⟧) (M : Matrix (Fin r) (Fin r) F⟦X⟧) (χ : F) (κ : Fin r → F) (nb : P →ₗ[O] P), Function.Injective (algebraMap O F) → (∀ c, θ c ∈ P' ↔ ∀ k, (X : O⟦X⟧) ^ m ∣ c k) → Λ X = X * η → IsUnit η → IsUnit M.det → constantCoeff p ≠ 0 → χ ≠ 0 → (∀ k : ℕ, 0 < k → χ ^ k ≠ 1) → (∀ u, κ u ≠ 0) → (∀ c c', nb (θ c) = θ c' → ∀ u, p * M.mulVec (fun k => Λ (c' k)) u = C (κ u) * rescale χ (M.mulVec (fun k => Λ (c k)) u) - M.mulVec (fun k => Λ (c k)) u) → ∃ hs : P' ≤ P'.comap nb, DiagWith ((Submodule.mapQ P' P' nb hs).baseChange F) ((Finset.univ : Finset (Fin r × Fin m)).val.map fun x => (κ x.1 * χ ^ (x.2 : ℕ) - 1) / constantCoeff p) := by sorry
