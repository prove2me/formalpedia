-- Prove2me | Theorems.hex_65.hex_1b.Thm_GlobalTheory_CMCurveTest_isVecOver_scaleVec
-- name    : GlobalTheory.CMCurveTest.isVecOver_scaleVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:17:35.955467+00:00
-- url     : https://prove2.me/theorems/651bd892-b44b-5573-a274-b0bf68d8c22f
-- title:
--   CMCurve Test: is Vec Over scale Vec
-- statement:
--   The CMCurve Test construction uses the is Vec Over scale Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PrimeSpectrumDualEq.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PrimeSpectrumDualEq.lean#L73-L81

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.CMCurveTest
variable {R : Type} [CommRing R]

theorem GlobalTheory.CMCurveTest.isVecOver_scaleVec {R' : Type} [CommRing R'] {f : R →+* R'} {A : Over (Sp R)} {A' : Over (Sp R')}
    {φ : A'.left ⟶ A.left} {v : epsR R ⟶ A} {v' : epsR R' ⟶ A'} (h : IsVecOver f φ v v') (c : R) :
    IsVecOver f φ (scaleVec c v) (scaleVec (f c) v') := by sorry
