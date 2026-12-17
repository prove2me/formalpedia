-- Prove2me | Theorems.hex_5a.hex_d9.Thm_GlobalTheory_AffineCurveSum_length_quot_eq
-- name    : GlobalTheory.AffineCurveSum.length_quot_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:55:25.06959+00:00
-- url     : https://prove2.me/theorems/5ad997f8-72a1-5101-a71c-c0658452abb3
-- title:
--   Affine Curve Sum: length quot eq
-- statement:
--   The Affine Curve Sum construction uses the length quot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineArithmeticCurveFinsumOrdLogEqLocalLengths.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineArithmeticCurveFinsumOrdLogEqLocalLengths.lean#L10-L22

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineArithmeticCurveFinsumOrdLogEqLocalLengths
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open GlobalTheory GlobalTheory.AffineCurveSum

theorem GlobalTheory.AffineCurveSum.length_quot_eq {B S : Type} [CommRing B] [CommRing S] [Algebra B S] (p : Submonoid B)
    [IsLocalization p S] (b : B) :
    Module.length S (S ⧸ Ideal.span {algebraMap B S b}) =
      Module.length (Localization p) (LocalizedModule p (B ⧸ Ideal.span {b})) := by sorry
