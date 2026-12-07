-- Prove2me | Theorems.hex_58.hex_fd.Thm_GlobalTheory_CompanionTheory_RankinSelberg_isEmpty_complexPlaces_rat
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.isEmpty_complexPlaces_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:28.34288+00:00
-- url     : https://prove2.me/theorems/58fda25f-895c-5c43-b54d-01ffdd05fda7
-- title:
--   Rankin Selberg: is Empty complex Places rat
-- statement:
--   The Rankin Selberg construction uses the is Empty complex Places rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianSchwartzBruhat.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianSchwartzBruhat.lean#L16-L18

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.isEmpty_complexPlaces_rat : IsEmpty {w : InfinitePlace ℚ // IsComplex w} := by sorry
