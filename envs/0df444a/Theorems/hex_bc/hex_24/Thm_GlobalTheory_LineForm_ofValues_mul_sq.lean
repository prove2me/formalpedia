-- Prove2me | Theorems.hex_bc.hex_24.Thm_GlobalTheory_LineForm_ofValues_mul_sq
-- name    : GlobalTheory.LineForm.ofValues_mul_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:20:59.936238+00:00
-- url     : https://prove2.me/theorems/bc241f9f-fc4d-57eb-b58e-2a1d2a06373a
-- title:
--   Line Form: of Values mul sq
-- statement:
--   The Line Form construction uses the of Values mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormSqZero.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormSqZero.lean#L19-L27

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_10.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.LineForm

theorem GlobalTheory.LineForm.ofValues_mul_sq {n : ℕ} (u v : ReciprocityTheory.L2DbarEstimates.V n → ℂ) :
    (ofValues (fun ξ η => u ξ * v η) : Ev n) * ofValues (fun ξ η => u ξ * v η) = 0 := by sorry
