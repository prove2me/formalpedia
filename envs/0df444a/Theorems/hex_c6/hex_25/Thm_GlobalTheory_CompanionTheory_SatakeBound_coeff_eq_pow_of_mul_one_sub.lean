-- Prove2me | Theorems.hex_c6.hex_25.Thm_GlobalTheory_CompanionTheory_SatakeBound_coeff_eq_pow_of_mul_one_sub
-- name    : GlobalTheory.CompanionTheory.SatakeBound.coeff_eq_pow_of_mul_one_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:52:15.713742+00:00
-- url     : https://prove2.me/theorems/c625f4fe-d3b3-564b-88a3-6b7bcf4814e2
-- title:
--   Satake Bound: coeff eq pow of mul one sub
-- statement:
--   The Satake Bound construction uses the coeff eq pow of mul one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffEqPowOfMulOneSub.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffEqPowOfMulOneSub.lean#L33-L43

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeffEqPowOfMulOneSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
open PowerSeries Filter Topology

theorem GlobalTheory.CompanionTheory.SatakeBound.coeff_eq_pow_of_mul_one_sub (H : ℂ⟦X⟧) (b : ℂ) (h : H * (1 - C b * X) = 1) (j : ℕ) :
    coeff j H = b ^ j := by sorry
