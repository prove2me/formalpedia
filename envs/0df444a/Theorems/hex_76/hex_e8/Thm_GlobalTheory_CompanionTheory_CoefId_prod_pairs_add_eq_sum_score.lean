-- Prove2me | Theorems.hex_76.hex_e8.Thm_GlobalTheory_CompanionTheory_CoefId_prod_pairs_add_eq_sum_score
-- name    : GlobalTheory.CompanionTheory.CoefId.prod_pairs_add_eq_sum_score
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:39.773907+00:00
-- url     : https://prove2.me/theorems/76e8f210-98cc-550e-9fbf-513040143c8f
-- title:
--   Coef Id: prod pairs add eq sum score
-- statement:
--   The Coef Id construction uses the prod pairs add eq sum score property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdPairSumsEqSumPowersetScore.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdPairSumsEqSumPowersetScore.lean#L8-L22

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_f5.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdPairSumsEqSumPowersetScore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId

theorem GlobalTheory.CompanionTheory.CoefId.prod_pairs_add_eq_sum_score {n : ℕ} (z : Fin n → ℂ) :
    ∏ p ∈ prs n, (z p.1 + z p.2) = ∑ T ∈ (prs n).powerset, ∏ a, z a ^ score T a := by sorry
