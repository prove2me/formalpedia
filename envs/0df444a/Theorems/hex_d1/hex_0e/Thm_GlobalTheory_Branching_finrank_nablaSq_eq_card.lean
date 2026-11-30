-- Prove2me | Theorems.hex_d1.hex_0e.Thm_GlobalTheory_Branching_finrank_nablaSq_eq_card
-- name    : GlobalTheory.Branching.finrank_nablaSq_eq_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:34:52.487383+00:00
-- url     : https://prove2.me/theorems/d10e0639-8530-5d59-9f7b-51c3e27626e8
-- title:
--   Branching: finrank nabla Sq eq card
-- statement:
--   The Branching construction uses the finrank nabla Sq eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankLeFinrankDirectSumBelow.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankLeFinrankDirectSumBelow.lean#L12-L18

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_58.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSsIdxInjective
import Definitions.hex_87.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankLeFinrankDirectSumBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
open GlobalTheory GlobalTheory.Branching

theorem GlobalTheory.Branching.finrank_nablaSq_eq_card (K : Type) [Field K] (N : ℕ) (lam : DomWeight N) :
    Module.finrank K (nablaSq K N lam) = Nat.card (ssIdx N N lam.natW) := by sorry
