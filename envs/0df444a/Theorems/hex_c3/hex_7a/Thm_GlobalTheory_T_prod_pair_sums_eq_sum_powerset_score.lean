-- Prove2me | Theorems.hex_c3.hex_7a.Thm_GlobalTheory_T_prod_pair_sums_eq_sum_powerset_score
-- name    : GlobalTheory.T.prod_pair_sums_eq_sum_powerset_score
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:51:40.715963+00:00
-- url     : https://prove2.me/theorems/c37a639a-0c30-53b3-9065-684ae9ca75e2
-- title:
--   T: prod pair sums eq sum powerset score
-- statement:
--   The T construction uses the prod pair sums eq sum powerset score property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdPairSumsEqSumPowersetScoreStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdPairSumsEqSumPowersetScoreStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f5.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdPairSumsEqSumPowersetScore
import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_52.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdPairSumsEqSumPowersetScoreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_pair_sums_eq_sum_powerset_score : ∀ {n : ℕ} (z : Fin n → ℂ), ∏ p ∈ prs n, (z p.1 + z p.2) = ∑ T ∈ (prs n).powerset, ∏ a, z a ^ score T a := by sorry
