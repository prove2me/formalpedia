-- Prove2me | Theorems.hex_9c.hex_02.Thm_GlobalTheory_TruncDiag_diag_of_model
-- name    : GlobalTheory.TruncDiag.diag_of_model
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:52:24.735547+00:00
-- url     : https://prove2.me/theorems/9c02e103-34e8-5960-875d-efc874ff7a76
-- title:
--   Trunc Diag: diag of model
-- statement:
--   The Trunc Diag construction uses the diag of model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L158-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L158-L217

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

theorem GlobalTheory.TruncDiag.diag_of_model {F Q : Type} [Field F] [AddCommGroup Q] [Module F Q] (r m : ℕ) (p : F⟦X⟧) (χ : F)
    (κ : Fin r → F) (hp : constantCoeff p ≠ 0) (hχ0 : χ ≠ 0) (hχ : ∀ k : ℕ, 0 < k → χ ^ k ≠ 1)
    (hκ : ∀ u, κ u ≠ 0) (f : Q →ₗ[F] Q) (Ψ : Q →ₗ[F] (Fin r × Fin m → F)) (hΨ : Function.Bijective Ψ)
    (hI : ∀ q, ∃ y, Ψ q = tr F r m y ∧ Ψ (f q) = tr F r m (opD p χ κ y)) :
    DiagWith f ((Finset.univ : Finset (Fin r × Fin m)).val.map
      fun x => (κ x.1 * χ ^ (x.2 : ℕ) - 1) / constantCoeff p) := by sorry
