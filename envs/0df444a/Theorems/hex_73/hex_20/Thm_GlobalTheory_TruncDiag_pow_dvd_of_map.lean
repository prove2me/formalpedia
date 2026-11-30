-- Prove2me | Theorems.hex_73.hex_20.Thm_GlobalTheory_TruncDiag_pow_dvd_of_map
-- name    : GlobalTheory.TruncDiag.pow_dvd_of_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:52:12.443797+00:00
-- url     : https://prove2.me/theorems/73206913-a522-5bee-8898-fbf7fbba995a
-- title:
--   Trunc Diag: pow dvd of map
-- statement:
--   The Trunc Diag construction uses the pow dvd of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L58-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L58-L85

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

theorem GlobalTheory.TruncDiag.pow_dvd_of_map {O F : Type} [CommRing O] [Field F] [Algebra O F] (Λ : O⟦X⟧ →ₐ[O] F⟦X⟧) (η : F⟦X⟧)
    (hinj : Function.Injective (algebraMap O F)) (hX : Λ X = X * η) (hη : IsUnit η) (m : ℕ) (c : O⟦X⟧)
    (hc : (X : F⟦X⟧) ^ m ∣ Λ c) : (X : O⟦X⟧) ^ m ∣ c := by sorry
