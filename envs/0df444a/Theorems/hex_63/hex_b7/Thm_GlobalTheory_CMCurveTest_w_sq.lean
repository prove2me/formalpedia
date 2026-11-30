-- Prove2me | Theorems.hex_63.hex_b7.Thm_GlobalTheory_CMCurveTest_w_sq
-- name    : GlobalTheory.CMCurveTest.w_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:17:51.475525+00:00
-- url     : https://prove2.me/theorems/63b7f569-cc04-43f4-97d6-bb4a6c08279d
-- title:
--   CMCurve Test: w sq
-- statement:
--   The CMCurve Test construction uses the w sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PrimeSpectrumDualEq.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PrimeSpectrumDualEq.lean#L12-L21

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

theorem GlobalTheory.CMCurveTest.w_sq {d : ℕ} (h4 : d % 4 = 3) {w : ℂ} (hw : w = (1 + Complex.I * √d) / 2) :
    w ^ 2 + (((1 + d) / 4 : ℕ) : ℂ) = w := by sorry
