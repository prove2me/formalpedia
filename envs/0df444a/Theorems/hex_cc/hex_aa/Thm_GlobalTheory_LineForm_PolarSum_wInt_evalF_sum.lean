-- Prove2me | Theorems.hex_cc.hex_aa.Thm_GlobalTheory_LineForm_PolarSum_wInt_evalF_sum
-- name    : GlobalTheory.LineForm.PolarSum.wInt_evalF_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:37:47.909523+00:00
-- url     : https://prove2.me/theorems/ccaaee1e-90a8-5b56-bb1a-0b3dfadbccc1
-- title:
--   Polar Sum: w Int eval F sum
-- statement:
--   The Polar Sum construction uses the w Int eval F sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralChernCombination.lean#L70-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralChernCombination.lean#L70-L93

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_a4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithVarComplexPointsCompact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
import Definitions.hex_62.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralChernCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PolarSum
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable [MeasurableSpace M] [BorelSpace M]
variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]

theorem GlobalTheory.LineForm.PolarSum.wInt_evalF_sum {ι κ : Type} (w : ι → A.Pt → Ev n) (hw : ∀ i, A.IsForm (fld A (w i))) (g : M → ℝ)
    (P : κ → MvPolynomial ι ℝ) (c : κ → ℝ) (s : Finset κ)
    (h : ∀ a ∈ s, ∀ ε : ℤˣ, Integrable g (A.part (evalF A w (P a)) ε)) :
    (∀ ε : ℤˣ, Integrable g (A.part (evalF A w (∑ a ∈ s, c a • P a)) ε)) ∧
      wInt A g (evalF A w (∑ a ∈ s, c a • P a)) = ∑ a ∈ s, c a * wInt A g (evalF A w (P a)) := by sorry
