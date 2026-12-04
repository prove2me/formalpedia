-- Prove2me | Theorems.hex_76.hex_4e.Thm_GlobalTheory_CompanionTheory_Godement_mul_le_half_add
-- name    : GlobalTheory.CompanionTheory.Godement.mul_le_half_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:34:18.715045+00:00
-- url     : https://prove2.me/theorems/764e65d2-2f01-5fe9-a67d-ed9c49440815
-- title:
--   Godement: mul le half add
-- statement:
--   The Godement construction uses the mul le half add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqIntegralSmulLe.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqIntegralSmulLe.lean#L27-L32

import Mathlib
import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_9a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqIntegralSmulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Godement

theorem GlobalTheory.CompanionTheory.Godement.mul_le_half_add (a b : ℝ≥0∞) : a * b ≤ 2⁻¹ * (a ^ 2 + b ^ 2) := by sorry
