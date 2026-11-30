-- Prove2me | Theorems.hex_b9.hex_a2.Thm_GlobalTheory_T_valuation_lt_one_of_pow_tendsto_zero
-- name    : GlobalTheory.T.valuation_lt_one_of_pow_tendsto_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:05:51.597336+00:00
-- url     : https://prove2.me/theorems/b9a2bfaa-a8cf-5a03-9512-1d0acfc7bc93
-- title:
--   T: valuation lt one of pow tendsto zero
-- statement:
--   The T construction uses the valuation lt one of pow tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfPowTendstoZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfPowTendstoZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfPowTendstoZero
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_73.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfPowTendstoZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_lt_one_of_pow_tendsto_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ t : kˣ, Filter.Tendsto (fun n : ℕ => (t : k) ^ n) Filter.atTop (nhds 0) → ValuativeRel.valuation k (t : k) < 1 := by sorry
