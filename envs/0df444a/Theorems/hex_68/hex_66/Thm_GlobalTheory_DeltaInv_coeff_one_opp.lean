-- Prove2me | Theorems.hex_68.hex_66.Thm_GlobalTheory_DeltaInv_coeff_one_opp
-- name    : GlobalTheory.DeltaInv.coeff_one_opp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:03:23.729612+00:00
-- url     : https://prove2.me/theorems/6866d703-0f3b-5d9b-a862-a87b8cd5b697
-- title:
--   Delta Inv: coeff one opp
-- statement:
--   The Delta Inv construction uses the coeff one opp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerRootsActFaithfullyLaurent.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerRootsActFaithfullyLaurent.lean#L58-L63

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_f4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootsActFaithfullyLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DeltaInv
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PsiShiftProof GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters

theorem GlobalTheory.DeltaInv.coeff_one_opp (k : Type) [Field k] (l : ℕ) [Fact l.Prime] [CharP k l] (z : ℤ_[l]) :
    PowerSeries.coeff 1 (onePlusPow k l z) = ZMod.castHom (dvd_refl l) k (PadicInt.toZMod z) := by sorry
