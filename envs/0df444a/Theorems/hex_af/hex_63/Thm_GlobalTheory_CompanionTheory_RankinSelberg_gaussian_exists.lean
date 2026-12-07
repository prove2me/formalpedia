-- Prove2me | Theorems.hex_af.hex_63.Thm_GlobalTheory_CompanionTheory_RankinSelberg_gaussian_exists
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.gaussian_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:31.291483+00:00
-- url     : https://prove2.me/theorems/af63e384-3130-5191-aef0-f55b2b699647
-- title:
--   Rankin Selberg: gaussian exists
-- statement:
--   The Rankin Selberg construction uses the gaussian exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianSchwartzBruhat.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianSchwartzBruhat.lean#L32-L39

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.gaussian_exists : Ad3.R.GS := by sorry
