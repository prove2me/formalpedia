-- Prove2me | Theorems.hex_7e.hex_89.Thm_GlobalTheory_CompanionTheory_RankinSelberg_norm_sq_mixedToEuclidean_rat
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.norm_sq_mixedToEuclidean_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:30.118978+00:00
-- url     : https://prove2.me/theorems/7e89e39f-cee0-53da-b125-1d9e75052ed4
-- title:
--   Rankin Selberg: norm sq mixed To Euclidean rat
-- statement:
--   The Rankin Selberg construction uses the norm sq mixed To Euclidean rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianSchwartzBruhat.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianSchwartzBruhat.lean#L20-L30

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_f6.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical SchwartzMap
noncomputable section

theorem GlobalTheory.CompanionTheory.RankinSelberg.norm_sq_mixedToEuclidean_rat (x : mixedSpace ℚ) :
    ‖GroundTheory.Global.mixedToEuclidean ℚ x‖ ^ 2 = ∑ w, x.1 w ^ 2 := by sorry
