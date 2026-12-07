-- Prove2me | Theorems.hex_87.hex_45.Thm_GlobalTheory_CompanionTheory_ModularTiling_mult_smul
-- name    : GlobalTheory.CompanionTheory.ModularTiling.mult_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:57.206325+00:00
-- url     : https://prove2.me/theorems/874579bc-2d5b-5b89-8204-3986e4a3c51c
-- title:
--   Modular Tiling: mult smul
-- statement:
--   The Modular Tiling construction uses the mult smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L115-L119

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

theorem GlobalTheory.CompanionTheory.ModularTiling.mult_smul (γ₀ : Γ) (z : ℍ) : mult Γ ((γ₀ : SL(2, ℤ)) • z) = mult Γ z := by sorry
