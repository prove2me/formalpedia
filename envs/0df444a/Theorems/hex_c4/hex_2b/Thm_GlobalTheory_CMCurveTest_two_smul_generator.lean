-- Prove2me | Theorems.hex_c4.hex_2b.Thm_GlobalTheory_CMCurveTest_two_smul_generator
-- name    : GlobalTheory.CMCurveTest.two_smul_generator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:47:35.804999+00:00
-- url     : https://prove2.me/theorems/c42bfa5f-fb02-4d6a-9b01-889d1f648a7e
-- title:
--   CMCurve Test: two smul generator
-- statement:
--   The CMCurve Test construction uses the two smul generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PrimeSpectrumDualEq.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PrimeSpectrumDualEq.lean#L124-L131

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

theorem GlobalTheory.CMCurveTest.two_smul_generator {P : Out.PolAV (Sp R)} {v : epsR R ⟶ P.A} {s : R →+* ℂ} {r : ℝ}
    (h : IsLieNormSq P v s r) : IsLieNormSq P (scaleVec 2 v) s (4 * r) ∧ IsLieNormSq P (scaleVec 0 v) s 0 := by sorry
