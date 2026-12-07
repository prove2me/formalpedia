-- Prove2me | Theorems.hex_9d.hex_92.Thm_GlobalTheory_CompanionTheory_ModularTiling_two_le_ncard
-- name    : GlobalTheory.CompanionTheory.ModularTiling.two_le_ncard
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:24.144611+00:00
-- url     : https://prove2.me/theorems/9d929744-140d-5bc6-bfb2-f88b2600f44c
-- title:
--   Modular Tiling: two le ncard
-- statement:
--   The Modular Tiling construction uses the two le ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L155-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L155-L168

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularGroup CongruenceSubgroup Complex
open scoped MatrixGroups Modular Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModularTiling
attribute [local instance] countableSL
variable (Γ : Subgroup SL(2, ℤ))
variable {Γ}

theorem GlobalTheory.CompanionTheory.ModularTiling.two_le_ncard (hneg : (-1 : SL(2, ℤ)) ∈ Γ) [Γ.FiniteIndex] (z : ℍ) :
    2 ≤ {γ : Γ | (γ : SL(2, ℤ)) • z ∈ tile Γ}.ncard := by sorry
