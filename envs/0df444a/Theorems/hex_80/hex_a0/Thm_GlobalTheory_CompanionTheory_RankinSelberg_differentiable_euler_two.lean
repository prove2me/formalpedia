-- Prove2me | Theorems.hex_80.hex_a0.Thm_GlobalTheory_CompanionTheory_RankinSelberg_differentiable_euler_two
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.differentiable_euler_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:24.316481+00:00
-- url     : https://prove2.me/theorems/80a0857d-0d5e-5dbf-8da5-4a0bd6bf9666
-- title:
--   Rankin Selberg: differentiable euler two
-- statement:
--   The Rankin Selberg construction uses the differentiable euler two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergArchimedeanFactor.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergArchimedeanFactor.lean#L13-L17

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.differentiable_euler_two : Differentiable ℂ (fun s : ℂ => 1 - (2 : ℂ) ^ (1 - s)) := by sorry
