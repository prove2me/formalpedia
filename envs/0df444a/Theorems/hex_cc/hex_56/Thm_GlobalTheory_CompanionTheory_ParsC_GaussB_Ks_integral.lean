-- Prove2me | Theorems.hex_cc.hex_56.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Ks_integral
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.Ks_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:36.442366+00:00
-- url     : https://prove2.me/theorems/cc56361c-2b48-5b37-91cc-2e3f132b9bf8
-- title:
--   Gauss B: Ks integral
-- statement:
--   The Gauss B construction uses the Ks integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L78-L82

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

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.Ks_integral (ε : ℝ) (hε : 0 < ε) (v : ℂ) :
    ∫ w : ℂ, Kf (ε • (w - v)) = (ε ^ 2)⁻¹ * ∫ w, Kf w := by sorry
