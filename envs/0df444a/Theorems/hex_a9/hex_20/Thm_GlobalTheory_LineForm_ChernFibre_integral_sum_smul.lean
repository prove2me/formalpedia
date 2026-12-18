-- Prove2me | Theorems.hex_a9.hex_20.Thm_GlobalTheory_LineForm_ChernFibre_integral_sum_smul
-- name    : GlobalTheory.LineForm.ChernFibre.integral_sum_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:08:43.728669+00:00
-- url     : https://prove2.me/theorems/a92013a2-9e4d-5d9e-9c15-25baef268b9b
-- title:
--   Chern Fibre: integral sum smul
-- statement:
--   The Chern Fibre construction uses the integral sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L62-L89

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_fe.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomialStatement
import Definitions.hex_39.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSumSmul
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.ChernFibre
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.LineForm.ChernFibre.integral_sum_smul [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {κ : Type} (S : Finset κ) (r : κ → ℝ) (α : κ → A.Fld) (h : ∀ a ∈ S, A.IsForm (α a)) :
    A.IsForm (∑ a ∈ S, ((r a : ℝ) : ℂ) • α a) ∧
      A.integral (∑ a ∈ S, ((r a : ℝ) : ℂ) • α a) = ∑ a ∈ S, r a * A.integral (α a) := by sorry
