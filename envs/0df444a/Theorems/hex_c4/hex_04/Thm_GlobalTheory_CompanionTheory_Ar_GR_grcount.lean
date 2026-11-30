-- Prove2me | Theorems.hex_c4.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_GR_grcount
-- name    : GlobalTheory.CompanionTheory.Ar.GR.grcount
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:12:46.198816+00:00
-- url     : https://prove2.me/theorems/c404fe8f-aaec-4f68-8cf9-584a5e42beba
-- title:
--   GR: grcount
-- statement:
--   The GR construction uses the grcount property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProductInequalitiesForceEquality.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProductInequalitiesForceEquality.lean#L9-L10

import Mathlib
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProductInequalitiesForceEquality
import Theorems.hex_f1.hex_64.Thm_PositivityTheory_HtPt_Rh_grcount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR

theorem GlobalTheory.CompanionTheory.Ar.GR.grcount : ∀ (T S : Type) [Fintype T] [Fintype S] (a b : ℕ), 0 < a → 0 < b → ∀ (x D d : T → S → NNReal) (r : S → NNReal) (cA cN cO : NNReal), cN ≠ 0 → (∀ t s, x t s ≤ D t s) → ∏ t, ∏ s, D t s = cA → (∏ t, ∏ s, x t s) ^ (a * b) = cN ^ 2 → cA ^ (a * b) = cN ^ 2 → (∀ s, ∏ t, d t s ≤ r s) → ∏ s, r s = cO → ∏ t, ∏ s, d t s = (∏ t, ∏ s, x t s) ^ b → cO ^ a = cN ^ 2 → (∀ t s, D t s = x t s) ∧ ∀ s, ∏ t, d t s = r s := by sorry
