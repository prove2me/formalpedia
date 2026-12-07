-- Prove2me | Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_HalfIntZero_hasSum_floorHalf
-- name    : GlobalTheory.CompanionTheory.HalfIntZero.hasSum_floorHalf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:24.13796+00:00
-- url     : https://prove2.me/theorems/a3999aab-2e09-5efb-a59d-3e17d5a379f2
-- title:
--   Half Int Zero: has Sum floor Half
-- statement:
--   The Half Int Zero construction uses the has Sum floor Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L12-L32

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumFloorHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntZero
variable {M : ℕ} [NeZero M]

theorem GlobalTheory.CompanionTheory.HalfIntZero.hasSum_floorHalf (p : ℕ) (X : ℂ) (hX : ‖(p : ℂ) * X ^ 2‖ < 1) :
    HasSum (fun j : ℕ => ((p ^ (j / 2) : ℕ) : ℂ) * X ^ j) ((1 - p * X ^ 2)⁻¹ + X * (1 - p * X ^ 2)⁻¹) := by sorry
