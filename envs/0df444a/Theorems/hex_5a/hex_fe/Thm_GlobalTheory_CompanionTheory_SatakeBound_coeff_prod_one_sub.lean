-- Prove2me | Theorems.hex_5a.hex_fe.Thm_GlobalTheory_CompanionTheory_SatakeBound_coeff_prod_one_sub
-- name    : GlobalTheory.CompanionTheory.SatakeBound.coeff_prod_one_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:52:19.641688+00:00
-- url     : https://prove2.me/theorems/5afe8ad6-8287-5cb1-aa62-fb56f3e0bc47
-- title:
--   Satake Bound: coeff prod one sub
-- statement:
--   The Satake Bound construction uses the coeff prod one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffEqPowOfMulOneSub.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffEqPowOfMulOneSub.lean#L45-L66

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

theorem GlobalTheory.CompanionTheory.SatakeBound.coeff_prod_one_sub {n : ℕ} (β : Fin n → ℂ) (r : ℕ) :
    coeff r (∏ i, (1 - C (β i) * X) : ℂ⟦X⟧) =
      (-1) ^ r * ∑ S ∈ Finset.powersetCard r Finset.univ, ∏ i ∈ S, β i := by sorry
