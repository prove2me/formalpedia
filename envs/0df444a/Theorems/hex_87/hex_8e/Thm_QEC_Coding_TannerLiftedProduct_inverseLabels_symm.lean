-- Prove2me | Theorems.hex_87.hex_8e.Thm_QEC_Coding_TannerLiftedProduct_inverseLabels_symm
-- name    : QEC.Coding.TannerLiftedProduct.inverseLabels_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T08:41:38.782332+00:00
-- url     : https://prove2.me/theorems/878e945a-dcba-4470-aa69-bf664b7024a2
-- title:
--   Tanner Lifted Product: inverse Labels symm
-- statement:
--   The Tanner Lifted Product construction uses the inverse Labels symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerTranspose.lean#L495-L502
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/TannerTranspose.lean#L495-L502

import Definitions.hex_39.hex_85.Def_QEC_Coding_ExpanderCodes_LiftedProductDuality
import Definitions.hex_9c.hex_f4.Def_QEC_Coding_ExpanderCodes_TannerGraphExpansion
import Definitions.hex_f3.hex_cc.Def_QEC_Coding_ExpanderCodes_TannerTranspose
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
universe u v
variable {F : Type u} {G W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Group G] [Fintype G] [DecidableEq G]
variable [Fintype W] [DecidableEq W]
variable [Fintype R] [DecidableEq R]
variable [Fintype R'] [DecidableEq R']
omit [Field F] [Fintype F] [DecidableEq F] [Fintype G]
    [DecidableEq G] [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] [Fintype R'] [DecidableEq R']

theorem QEC.Coding.TannerLiftedProduct.inverseLabels_symm
    (label targetLabel : W → G) (inverseDirection : W ≃ W)
    (hInverse : ∀ a, targetLabel (inverseDirection a) = (label a)⁻¹) :
    ∀ b, label (inverseDirection.symm b) = (targetLabel b)⁻¹ := by sorry
