-- Prove2me | Theorems.hex_b0.hex_45.Thm_GlobalTheory_CoefHeight_val_coeff_prod_X_sub_C_le
-- name    : GlobalTheory.CoefHeight.val_coeff_prod_X_sub_C_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:49:11.739145+00:00
-- url     : https://prove2.me/theorems/b0452ecc-7f63-5b4d-a21b-0f896a0cd5bc
-- title:
--   Coef Height: val coeff prod X sub C le
-- statement:
--   The Coef Height construction uses the val coeff prod X sub C le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NnnormMinpolyCoeffFinitePlaceLePow.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NnnormMinpolyCoeffFinitePlaceLePow.lean#L12-L28

import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_0e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NnnormMinpolyCoeffFinitePlaceLePow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open Classical
open GlobalTheory GlobalTheory.CoefHeight
open Polynomial

theorem GlobalTheory.CoefHeight.val_coeff_prod_X_sub_C_le {K : Type} [Field K] (w : Valuation K ℝ≥0) {M : ℝ≥0} (hM : 1 ≤ M)
    (s : Multiset K) (hs : ∀ z ∈ s, w z ≤ M) (j : ℕ) :
    w ((s.map fun a => X - C a).prod.coeff j) ≤ M ^ Multiset.card s := by sorry
