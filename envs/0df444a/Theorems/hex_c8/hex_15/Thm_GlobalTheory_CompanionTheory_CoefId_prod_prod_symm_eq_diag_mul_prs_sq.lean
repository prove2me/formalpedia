-- Prove2me | Theorems.hex_c8.hex_15.Thm_GlobalTheory_CompanionTheory_CoefId_prod_prod_symm_eq_diag_mul_prs_sq
-- name    : GlobalTheory.CompanionTheory.CoefId.prod_prod_symm_eq_diag_mul_prs_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:38.679407+00:00
-- url     : https://prove2.me/theorems/c8157b5c-b2ad-4de2-b6d5-cd908c996a8f
-- title:
--   Coef Id: prod prod symm eq diag mul prs sq
-- statement:
--   The Coef Id construction uses the prod prod symm eq diag mul prs sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylDenominatorProduct.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylDenominatorProduct.lean#L8-L42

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

theorem GlobalTheory.CompanionTheory.CoefId.prod_prod_symm_eq_diag_mul_prs_sq {n : ℕ} (g : Fin n → Fin n → ℂ) (hg : ∀ a b, g a b = g b a) :
    ∏ a, ∏ b, g a b = (∏ a, g a a) * (∏ p ∈ prs n, g p.1 p.2) ^ 2 := by sorry
