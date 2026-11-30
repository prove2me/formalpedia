-- Prove2me | Theorems.hex_a7.hex_dd.Thm_QEC_Coding_TannerLiftedProduct_JacobiTripleProductCore_prod_coeff_delta
-- name    : QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore.prod_coeff_delta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:08:54.560264+00:00
-- url     : https://prove2.me/theorems/a7ddb942-ec34-4a31-a5ba-abb31234f445
-- title:
--   Jacobi Triple Product Core: prod coeff delta
-- statement:
--   The Jacobi Triple Product Core construction uses the prod coeff delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiTripleProductCore.lean#L282-L291
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiTripleProductCore.lean#L282-L291

import Mathlib
import Definitions.hex_26.hex_84.Def_QEC_Coding_ExpanderCodes_JacobiTripleProductCore
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore._p2m_local_instance_23589ab013_50
open PowerSeries

theorem QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore.prod_coeff_delta (m : ℕ) (f : ℕ → R) (k : ℕ)
    (hf : ∀ i < k, ∀ j ≤ m, (f i).coeff j = if j = 0 then 1 else 0)
    (j : ℕ) (hj : j ≤ m) :
    (∏ i ∈ Finset.range k, f i).coeff j = if j = 0 then 1 else 0 := by sorry
