-- Prove2me | Theorems.hex_85.hex_76.Thm_GlobalTheory_CompanionTheory_Satake_bound_arith
-- name    : GlobalTheory.CompanionTheory.Satake.bound_arith
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:52:40.441149+00:00
-- url     : https://prove2.me/theorems/85769c4e-64aa-5de5-97e8-9f122528f50f
-- title:
--   Satake: bound arith
-- statement:
--   The Satake construction uses the bound arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoZeroOfSumSqLe.lean#L52-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoZeroOfSumSqLe.lean#L52-L67

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_5a.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisTer
import Definitions.hex_f3.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoZeroOfSumSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Satake

theorem GlobalTheory.CompanionTheory.Satake.bound_arith (r : ℝ) (hr : 0 < r) (m j : ℕ) (W H a b : ℝ)
    (hcs : (W * ((r ^ ((m + 1) * j))⁻¹ * H)) ^ 2 ≤ a * b) :
    W ^ 2 * (H / r ^ j) ^ 2 ≤ a * ((r ^ 2) ^ (j * m) * b) := by sorry
