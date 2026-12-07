-- Prove2me | Theorems.hex_c4.hex_46.Thm_GlobalTheory_CompanionTheory_ModularTiling_mult_eq_ncard
-- name    : GlobalTheory.CompanionTheory.ModularTiling.mult_eq_ncard
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:49.283331+00:00
-- url     : https://prove2.me/theorems/c446b7bb-85f5-5297-9001-268207953d22
-- title:
--   Modular Tiling: mult eq ncard
-- statement:
--   The Modular Tiling construction uses the mult eq ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L103-L113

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

theorem GlobalTheory.CompanionTheory.ModularTiling.mult_eq_ncard [Γ.FiniteIndex] (z : ℍ) :
    mult Γ z = ({γ : Γ | (γ : SL(2, ℤ)) • z ∈ tile Γ}.ncard : ℝ≥0∞) := by sorry
