-- Prove2me | Theorems.hex_78.hex_e7.Thm_GlobalTheory_CompanionTheory_ModularTiling_hasSum_weight
-- name    : GlobalTheory.CompanionTheory.ModularTiling.hasSum_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:09.040636+00:00
-- url     : https://prove2.me/theorems/78e7bc1e-90fe-5748-871e-e3ea57f8aa61
-- title:
--   Modular Tiling: has Sum weight
-- statement:
--   The Modular Tiling construction uses the has Sum weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L133-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L133-L153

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

theorem GlobalTheory.CompanionTheory.ModularTiling.hasSum_weight [Γ.FiniteIndex] (z : ℍ) :
    HasSum (fun γ : Γ => weight Γ ((γ : SL(2, ℤ)) • z)) 2 := by sorry
