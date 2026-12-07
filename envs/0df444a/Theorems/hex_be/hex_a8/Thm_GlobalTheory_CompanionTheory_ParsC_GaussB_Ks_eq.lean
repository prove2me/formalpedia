-- Prove2me | Theorems.hex_be.hex_a8.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Ks_eq
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.Ks_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:02.097588+00:00
-- url     : https://prove2.me/theorems/bea88193-8ff0-526b-94b6-5dc35c78bebd
-- title:
--   Gauss B: Ks eq
-- statement:
--   The Gauss B construction uses the Ks eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L86-L93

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

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.Ks_eq (ε : ℝ) (hε : 0 < ε) (v w : ℂ) :
    Kf (ε • (w - v)) = (1 + (ε * ‖w - v‖) ^ 2) * gw ε v w := by sorry
