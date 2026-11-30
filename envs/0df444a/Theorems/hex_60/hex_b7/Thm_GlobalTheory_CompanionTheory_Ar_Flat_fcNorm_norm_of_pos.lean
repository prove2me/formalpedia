-- Prove2me | Theorems.hex_60.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcNorm_norm_of_pos
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.fcNorm_norm_of_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:04:07.416558+00:00
-- url     : https://prove2.me/theorems/60b74824-ef76-49a0-8c83-61455f094e4c
-- title:
--   Flat: fc Norm norm of pos
-- statement:
--   The Flat construction uses the fc Norm norm of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RiemannFormPeriodDeterminantBound.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RiemannFormPeriodDeterminantBound.lean#L8-L14

import Mathlib
import Definitions.hex_50.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FcIndepDetNeZeroOfRank
import Definitions.hex_d6.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.fcNorm_norm_of_pos {z : ℂ} (hz : 0 < z) : ‖z‖ = z.re := by sorry
