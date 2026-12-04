-- Prove2me | Theorems.hex_5c.hex_90.Thm_GlobalTheory_UnramDoublingProof_qpow_mul_inv_mul_qpow_eq
-- name    : GlobalTheory.UnramDoublingProof.qpow_mul_inv_mul_qpow_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:07:09.287521+00:00
-- url     : https://prove2.me/theorems/5c903aa4-1ef9-5813-8c28-97a538c5b727
-- title:
--   Unram Doubling Proof: qpow mul inv mul qpow eq
-- statement:
--   The Unram Doubling Proof construction uses the qpow mul inv mul qpow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCommensuratedKO.lean#L94-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCommensuratedKO.lean#L94-L102

import Mathlib
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_1b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasBoundedSumsOne
import Definitions.hex_93.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasSumSphericalFunctionDoublingLengthStatement
import Definitions.hex_7f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBorelSphericalSameDoubleCosetSumsZonalStatement
import Definitions.hex_34.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BiInvariantReplaceSameDoubleCosetSums
import Definitions.hex_dd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightInvariantEqSumOpenSubgroupCosets
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.GLDoubling
open GlobalTheory GlobalTheory.UnramDoublingProof

theorem GlobalTheory.UnramDoublingProof.qpow_mul_inv_mul_qpow_eq {q n : ℕ} (hq : 0 < q) (i : Fin n) (a s : ℂ) :
    (q : ℂ) ^ (i : ℕ) * (a * (((q : ℝ) ^ (((i : ℕ) : ℝ) - ((n : ℝ) - 1) / 2) : ℝ) : ℂ))⁻¹ *
      (q : ℂ) ^ (-((n : ℂ) / 2 + s)) = a⁻¹ * (q : ℂ) ^ (-(s + 1 / 2)) := by sorry
