-- Prove2me | Theorems.hex_a6.hex_00.Thm_GlobalTheory_CompanionTheory_CoefId_prod_prs_eq_iter
-- name    : GlobalTheory.CompanionTheory.CoefId.prod_prs_eq_iter
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:44.871289+00:00
-- url     : https://prove2.me/theorems/a600c123-2cf6-5b09-b3ba-365b5a17f3f0
-- title:
--   Coef Id: prod prs eq iter
-- statement:
--   The Coef Id construction uses the prod prs eq iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VandermondeSquares.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VandermondeSquares.lean#L10-L14

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_f4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VandermondeSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId

theorem GlobalTheory.CompanionTheory.CoefId.prod_prs_eq_iter {n : ℕ} (f : Fin n × Fin n → ℂ) :
    ∏ p ∈ prs n, f p = ∏ i : Fin n, ∏ j ∈ Ioi i, f (i, j) := by sorry
