-- Prove2me | Theorems.hex_aa.hex_04.Thm_GlobalTheory_KinfCover_galOA_evO
-- name    : GlobalTheory.KinfCover.galOA_evO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:46.444513+00:00
-- url     : https://prove2.me/theorems/aa0476f9-170f-5f5b-bbf4-e07693ec8a07
-- title:
--   Kinf Cover: gal OA ev O
-- statement:
--   The Kinf Cover construction uses the gal OA ev O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs.lean#L106-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs.lean#L106-L134

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_79.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KinfCover
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a]
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
variable {e : ℕ} [NeZero e] (ϖ : PiSys l e)
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]

theorem GlobalTheory.KinfCover.galOA_evO {k : GQ l} (z : Fq l a) (hz : Fq.val l a z = ϖ.kummer k) (h : O⟦X⟧) :
    galOA O k (ϖ.evO O h) =
      glue (constA t) (ϖ.evO O) fun τ => rescale (emb t τ (WittVector.teichmuller l z)) h := by sorry
