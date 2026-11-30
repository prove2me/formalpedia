-- Prove2me | Theorems.hex_bc.hex_c9.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalSpecialFibreToPrimeField_geometricallyReduced
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalSpecialFibreToPrimeField_geometricallyReduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T04:35:12.504734+00:00
-- url     : https://prove2.me/theorems/bcc93f08-aeec-4de9-823c-38d87d447671
-- title:
--   Tanner Lifted Product: lps Original Special Fibre To Prime Field geometrically Reduced
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Special Fibre To Prime Field geometrically Reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalGeometricallyReducedSpecialFiber.lean#L22-L28
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalGeometricallyReducedSpecialFiber.lean#L22-L28

import Definitions.hex_e6.hex_db.Def_QEC_Coding_AlgebraicGeometry_Schemes_PrimeReducedBaseChange
import Definitions.hex_3e.hex_1c.Def_QEC_Coding_ExpanderCodes_LPSOriginalReducedSpecialFiber
import Definitions.hex_b8.hex_c9.Def_QEC_Coding_ExpanderCodes_LPSOriginalGeometricallyReducedSpecialFiber
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalSpecialFibreToPrimeField_geometricallyReduced
    (p : ℕ) [Fact p.Prime] (N : ℕ) [NeZero N] (hN : 0 < N)
    (hpN : ¬ p ∣ N) :
    GeometricallyReduced (lpsOriginalSpecialFibreToPrimeField p N hN) := by sorry
