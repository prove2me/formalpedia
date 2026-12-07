-- Prove2me | Theorems.hex_d8.hex_41.Thm_GlobalTheory_CompanionTheory_ModularTiling_isClosed_fd
-- name    : GlobalTheory.CompanionTheory.ModularTiling.isClosed_fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:15.315826+00:00
-- url     : https://prove2.me/theorems/d841f975-cbc9-51b2-adc8-d6dcaf84a28e
-- title:
--   Modular Tiling: is Closed fd
-- statement:
--   The Modular Tiling construction uses the is Closed fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L53-L58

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

theorem GlobalTheory.CompanionTheory.ModularTiling.isClosed_fd : IsClosed (𝒟 : Set ℍ) := by sorry
