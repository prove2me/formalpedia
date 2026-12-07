-- Prove2me | Theorems.hex_68.hex_91.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Ks_int
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.Ks_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:47.88175+00:00
-- url     : https://prove2.me/theorems/68911e00-5214-51ce-8105-5aab7d5dc4a9
-- title:
--   Gauss B: Ks int
-- statement:
--   The Gauss B construction uses the Ks int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L75-L76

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

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.Ks_int (ε : ℝ) (hε : 0 < ε) (v : ℂ) : Integrable (fun w : ℂ => Kf (ε • (w - v))) := by sorry
