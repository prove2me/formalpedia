-- Prove2me | Theorems.hex_60.hex_b0.Thm_GlobalTheory_T_weierstrassP_superlattice_half_period_prod
-- name    : GlobalTheory.T.weierstrassP_superlattice_half_period_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:55:53.936828+00:00
-- url     : https://prove2.me/theorems/60b0e169-e67b-5e4b-b0a7-46386e75c5e5
-- title:
--   T: weierstrass P superlattice half period prod
-- statement:
--   The T construction uses the weierstrass P superlattice half period prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeierstrassPSuperlatticeHalfPeriodProdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeierstrassPSuperlatticeHalfPeriodProdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weierstrassP_superlattice_half_period_prod : ∀ (L L' : PeriodPair) (T : Finset ℂ) (w : ℂ), L.lattice ≤ L'.lattice → (∀ t ∈ T, t ∈ L'.lattice ∧ t ∉ L.lattice) → (∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ L.lattice → t = t') → (∀ x ∈ L'.lattice, x ∈ L.lattice ∨ ∃ t ∈ T, x - t ∈ L.lattice) → 2 * w ∈ L.lattice → w ∉ L'.lattice → ∀ z, z ∉ L'.lattice → (L'.weierstrassP z - L'.weierstrassP w) * ∏ t ∈ T, (L.weierstrassP z - L.weierstrassP t) = (L.weierstrassP z - L.weierstrassP w) * ∏ t ∈ T, (L.weierstrassP z - L.weierstrassP (w + t)) := by sorry
