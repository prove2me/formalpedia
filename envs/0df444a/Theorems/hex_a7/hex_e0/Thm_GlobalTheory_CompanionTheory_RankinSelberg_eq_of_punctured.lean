-- Prove2me | Theorems.hex_a7.hex_e0.Thm_GlobalTheory_CompanionTheory_RankinSelberg_eq_of_punctured
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.eq_of_punctured
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:14.524486+00:00
-- url     : https://prove2.me/theorems/a7e07715-2130-55c9-8ad4-e272f132a21e
-- title:
--   Rankin Selberg: eq of punctured
-- statement:
--   The Rankin Selberg construction uses the eq of punctured property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergArchimedeanFactor.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergArchimedeanFactor.lean#L8-L11

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ed.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergArchimedeanFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg

theorem GlobalTheory.CompanionTheory.RankinSelberg.eq_of_punctured {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : f =ᶠ[𝓝[≠] a] g) : f a = g a := by sorry
