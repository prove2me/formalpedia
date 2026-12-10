-- Prove2me | Theorems.hex_50.hex_fa.Thm_GlobalTheory_SecJet_coeff_scalePoly
-- name    : GlobalTheory.SecJet.coeff_scalePoly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:32:04.127614+00:00
-- url     : https://prove2.me/theorems/50fadde7-e850-581a-9dd5-67918c311807
-- title:
--   Sec Jet: coeff scale Poly
-- statement:
--   The Sec Jet construction uses the coeff scale Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L159-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L159-L167

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_07.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.SecJet
variable {R : Type} [CommRing R]

theorem GlobalTheory.SecJet.coeff_scalePoly (a : R) {k : ℕ} (m : Fin k →₀ ℕ) (p : MvPolynomial (Fin k) R) :
    MvPolynomial.coeff m (scalePoly a k p) = a ^ (∑ j, m j) * MvPolynomial.coeff m p := by sorry
