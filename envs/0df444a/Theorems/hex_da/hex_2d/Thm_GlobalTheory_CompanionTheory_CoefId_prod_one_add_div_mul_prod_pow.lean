-- Prove2me | Theorems.hex_da.hex_2d.Thm_GlobalTheory_CompanionTheory_CoefId_prod_one_add_div_mul_prod_pow
-- name    : GlobalTheory.CompanionTheory.CoefId.prod_one_add_div_mul_prod_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:39.32215+00:00
-- url     : https://prove2.me/theorems/da2d42f0-389c-5a95-9a16-aa3424df29a5
-- title:
--   Coef Id: prod one add div mul prod pow
-- statement:
--   The Coef Id construction uses the prod one add div mul prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylDenominatorProduct.lean#L44-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylDenominatorProduct.lean#L44-L68

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_fb.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylDenominatorProduct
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

theorem GlobalTheory.CompanionTheory.CoefId.prod_one_add_div_mul_prod_pow {n : ℕ} (z : Fin n → ℂ) (hz : ∀ a, z a ≠ 0) :
    (∏ a, ∏ b, (1 + z a / z b)) * (∏ a, z a) ^ (n - 1)
      = 2 ^ n * (∏ p ∈ prs n, (z p.1 + z p.2)) ^ 2 := by sorry
