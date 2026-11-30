-- Prove2me | Theorems.hex_81.hex_17.Thm_GlobalTheory_Published_exists_smul_mem_delSq_of_simple
-- name    : GlobalTheory.Published.exists_smul_mem_delSq_of_simple
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:24.935135+00:00
-- url     : https://prove2.me/theorems/8117a413-fd9b-5ad1-a15a-c31f54d2d0a2
-- title:
--   Published: exists smul mem del Sq of simple
-- statement:
--   The Published construction uses the exists smul mem del Sq of simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/WeylDualWeylLatticesAgreeOfLowestAlcove.lean#L72-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/WeylDualWeylLatticesAgreeOfLowestAlcove.lean#L72-L117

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

theorem GlobalTheory.Published.exists_smul_mem_delSq_of_simple (h : InducedSimpleLowestAlcove) (p : ℕ) (hp : p.Prime) (N : ℕ)
    (lam : DomWeight N)
    (hl : ∀ i j : Fin N, i < j → lam.w i - lam.w j + ((j : ℕ) - (i : ℕ) : ℤ) ≤ (p : ℤ)) :
    ∃ c : ℤ, ¬ (p : ℤ) ∣ c ∧ ∀ f ∈ nablaSq ℤ N lam, c • f ∈ delSq ℤ N lam := by sorry
