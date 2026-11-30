-- Prove2me | Theorems.hex_92.hex_f7.Thm_GlobalTheory_TruncDiag_map_pow_dvd
-- name    : GlobalTheory.TruncDiag.map_pow_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:51:12.722823+00:00
-- url     : https://prove2.me/theorems/92f71db9-25c1-58db-9719-7c0461d40bb6
-- title:
--   Trunc Diag: map pow dvd
-- statement:
--   The Trunc Diag construction uses the map pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L87-L91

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

theorem GlobalTheory.TruncDiag.map_pow_dvd {O F : Type} [CommRing O] [Field F] [Algebra O F] (Λ : O⟦X⟧ →ₐ[O] F⟦X⟧) (η : F⟦X⟧)
    (hX : Λ X = X * η) (m : ℕ) (c : O⟦X⟧) (hc : (X : O⟦X⟧) ^ m ∣ c) : (X : F⟦X⟧) ^ m ∣ Λ c := by sorry
