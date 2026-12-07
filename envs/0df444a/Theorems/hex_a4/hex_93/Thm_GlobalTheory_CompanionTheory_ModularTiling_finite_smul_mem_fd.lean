-- Prove2me | Theorems.hex_a4.hex_93.Thm_GlobalTheory_CompanionTheory_ModularTiling_finite_smul_mem_fd
-- name    : GlobalTheory.CompanionTheory.ModularTiling.finite_smul_mem_fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:57.140571+00:00
-- url     : https://prove2.me/theorems/a4934b34-0494-5ca7-809d-3c580820bc1c
-- title:
--   Modular Tiling: finite smul mem fd
-- statement:
--   The Modular Tiling construction uses the finite smul mem fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L9-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L9-L39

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

theorem GlobalTheory.CompanionTheory.ModularTiling.finite_smul_mem_fd (z : ℍ) : {g : SL(2, ℤ) | g • z ∈ 𝒟}.Finite := by sorry
