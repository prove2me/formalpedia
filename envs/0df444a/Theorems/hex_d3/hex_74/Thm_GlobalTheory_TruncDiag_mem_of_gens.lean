-- Prove2me | Theorems.hex_d3.hex_74.Thm_GlobalTheory_TruncDiag_mem_of_gens
-- name    : GlobalTheory.TruncDiag.mem_of_gens
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:51:04.119191+00:00
-- url     : https://prove2.me/theorems/d37443bc-b9e7-4138-abca-32240a22bd51
-- title:
--   Trunc Diag: mem of gens
-- statement:
--   The Trunc Diag construction uses the mem of gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L37-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L37-L56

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

theorem GlobalTheory.TruncDiag.mem_of_gens {S : Type} [CommRing S] {r : ℕ} (m : ℕ) (h : Fin r → ℕ → S⟦X⟧) (hh : ∀ k n, IsUnit (h k n))
    (N : Submodule S (Fin r → S⟦X⟧)) (h0 : ∀ y : Fin r → S⟦X⟧, (∀ k, (X : S⟦X⟧) ^ m ∣ y k) → y ∈ N)
    (h1 : ∀ k n, n < m → (Pi.single k (X ^ n * h k n) : Fin r → S⟦X⟧) ∈ N) (y : Fin r → S⟦X⟧) : y ∈ N := by sorry
