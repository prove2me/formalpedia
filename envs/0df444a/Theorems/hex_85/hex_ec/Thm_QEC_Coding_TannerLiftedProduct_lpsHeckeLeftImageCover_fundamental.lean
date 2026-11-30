-- Prove2me | Theorems.hex_85.hex_ec.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckeLeftImageCover_fundamental
-- name    : QEC.Coding.TannerLiftedProduct.lpsHeckeLeftImageCover_fundamental
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T13:01:59.683814+00:00
-- url     : https://prove2.me/theorems/85ecb605-de8b-406f-a35f-07cf7e30ee95
-- title:
--   Tanner Lifted Product: lps Hecke Left Image Cover fundamental
-- statement:
--   The A-image first cover is a genuine domain for the same effective upper-right intersection.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSHeckeCommonDomain.lean#L111-L121
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSHeckeCommonDomain.lean#L111-L121

import Definitions.hex_c7.hex_8f.Def_QEC_Coding_ExpanderCodes_LPSHeckeEffectiveCovers
import Definitions.hex_4d.hex_78.Def_QEC_Coding_ExpanderCodes_LPSHeckePeterssonIntegrals
import Definitions.hex_0f.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSHeckeCommonDomain
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex MeasureTheory Set UpperHalfPlane Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Modular NNReal ENNReal Pointwise
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsHeckeLeftImageCover_fundamental (N p : ℕ) [Fact p.Prime]
    (hNp : p.Coprime N) {s : Set ℍ}
    (hs : IsFundamentalDomain (lpsEffectiveGamma0 N) s volume) :
    IsFundamentalDomain (lpsEffectiveHeckeConjugateIntersection N p)
      (lpsHeckeUpperGL ℝ p none •
        (⋃i,(lpsHeckeIntersectionEffectiveRepresentative N p hNp i)⁻¹ • s)) volume := by sorry
