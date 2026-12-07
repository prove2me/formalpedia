-- Prove2me | Theorems.hex_d1.hex_22.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Kf_le
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.Kf_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:02.740558+00:00
-- url     : https://prove2.me/theorems/d1221ba5-e6c3-5622-9dcc-1b498239b935
-- title:
--   Gauss B: Kf le
-- statement:
--   The Gauss B construction uses the Kf le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L52-L57

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.Kf_le (w : ℂ) : Kf w ≤ 216 := by sorry
