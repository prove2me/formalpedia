-- Prove2me | Theorems.hex_aa.hex_6b.Thm_GlobalTheory_CompanionTheory_RSUnram_tsum_hs_sq
-- name    : GlobalTheory.CompanionTheory.RSUnram.tsum_hs_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:46.787111+00:00
-- url     : https://prove2.me/theorems/aa6bedf0-cd6b-51b5-b7c4-34f5b3ffb56b
-- title:
--   RSUnram: tsum hs sq
-- statement:
--   The RSUnram construction uses the tsum hs sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedRankinSelbergLocalFactor.lean#L85-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedRankinSelbergLocalFactor.lean#L85-L162

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d2.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedCharacterEquivariance
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Definitions.hex_32.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedGaugeEstimate
import Definitions.hex_30.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeEsymmLMulSchur
import Definitions.hex_50.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnram

theorem GlobalTheory.CompanionTheory.RSUnram.tsum_hs_sq {α β x : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hx : ‖x‖ < 1) :
    (Summable fun n => hs α β n ^ 2 * x ^ n) ∧
    (∑' n, hs α β n ^ 2 * x ^ n) * ((1 - α * β * x) * (1 - α ^ 2 * x) * (1 - β ^ 2 * x)) =
      1 + α * β * x := by sorry
