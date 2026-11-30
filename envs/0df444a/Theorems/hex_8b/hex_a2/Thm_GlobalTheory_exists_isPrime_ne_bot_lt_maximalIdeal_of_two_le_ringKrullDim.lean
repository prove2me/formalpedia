-- Prove2me | Theorems.hex_8b.hex_a2.Thm_GlobalTheory_exists_isPrime_ne_bot_lt_maximalIdeal_of_two_le_ringKrullDim
-- name    : GlobalTheory.exists_isPrime_ne_bot_lt_maximalIdeal_of_two_le_ringKrullDim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:46:04.841146+00:00
-- url     : https://prove2.me/theorems/8ba24653-d72b-550b-a1d4-d1706733ceee
-- title:
--   Global Theory: exists is Prime ne bot lt maximal Ideal of two le ring Krull Dim
-- statement:
--   The Global Theory construction uses the exists is Prime ne bot lt maximal Ideal of two le ring Krull Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca.lean#L10-L27

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_4e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.exists_isPrime_ne_bot_lt_maximalIdeal_of_two_le_ringKrullDim (R : Type) [CommRing R]
    [IsLocalRing R] (h : 2 ≤ ringKrullDim R) :
    ∃ q : Ideal R, q.IsPrime ∧ q ≠ ⊥ ∧ q < maximalIdeal R := by sorry
