-- Prove2me | Theorems.hex_cd.hex_40.Thm_GlobalTheory_CycRing_sum_mu_mul
-- name    : GlobalTheory.CycRing.sum_mu_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:42:15.361215+00:00
-- url     : https://prove2.me/theorems/cd4061cd-5e0b-5f2f-acf5-a483a61a62eb
-- title:
--   Cyc Ring: sum mu mul
-- statement:
--   The Cyc Ring construction uses the sum mu mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomic.lean#L122-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomic.lean#L122-L136

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
variable (l : ℕ) [hl : Fact l.Prime]
variable {l}

theorem GlobalTheory.CycRing.sum_mu_mul {M : Type} [AddCommMonoid M] (f : ℤ_[l] → M) {t : ℤ_[l]} (ht : t ^ (l - 1) = 1) :
    ∑ z ∈ mu l, f (t * z) = ∑ z ∈ mu l, f z := by sorry
