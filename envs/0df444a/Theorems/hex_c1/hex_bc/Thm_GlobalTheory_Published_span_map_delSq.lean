-- Prove2me | Theorems.hex_c1.hex_bc.Thm_GlobalTheory_Published_span_map_delSq
-- name    : GlobalTheory.Published.span_map_delSq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:11:29.07324+00:00
-- url     : https://prove2.me/theorems/c1bce878-efb2-5744-8b5c-3961bf0c53a7
-- title:
--   Published: span map del Sq
-- statement:
--   The Published construction uses the span map del Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/WeylDualWeylLatticesAgreeOfLowestAlcove.lean#L26-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/WeylDualWeylLatticesAgreeOfLowestAlcove.lean#L26-L49

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.span_map_delSq (R A : Type) [CommRing R] [CommRing A] (φ : R →+* A) (N : ℕ) (lam : DomWeight N) :
    Submodule.span A (map φ '' (delSq R N lam : Set (MvPolynomial (Fin N × Fin N) R))) = delSq A N lam := by sorry
