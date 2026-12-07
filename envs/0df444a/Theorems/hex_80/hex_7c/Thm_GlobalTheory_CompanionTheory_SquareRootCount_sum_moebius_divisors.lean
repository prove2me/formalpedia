-- Prove2me | Theorems.hex_80.hex_7c.Thm_GlobalTheory_CompanionTheory_SquareRootCount_sum_moebius_divisors
-- name    : GlobalTheory.CompanionTheory.SquareRootCount.sum_moebius_divisors
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:57.014478+00:00
-- url     : https://prove2.me/theorems/807cda50-40a4-56d5-bc3e-781d3f567db3
-- title:
--   Square Root Count: sum moebius divisors
-- statement:
--   The Square Root Count construction uses the sum moebius divisors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L67-L71

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareRootCount

theorem GlobalTheory.CompanionTheory.SquareRootCount.sum_moebius_divisors {m : ℕ} (hm : m ≠ 0) :
    ∑ g ∈ m.divisors, ArithmeticFunction.moebius g = if m = 1 then 1 else 0 := by sorry
