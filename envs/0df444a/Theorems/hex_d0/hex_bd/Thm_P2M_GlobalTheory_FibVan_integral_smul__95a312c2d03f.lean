-- Prove2me | Theorems.hex_d0.hex_bd.Thm_P2M_GlobalTheory_FibVan_integral_smul__95a312c2d03f
-- name    : P2M_GlobalTheory_FibVan_integral_smul__95a312c2d03f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:30:11.622488+00:00
-- url     : https://prove2.me/theorems/d0bdcabb-704f-5b6e-aa88-bf1cb015f8f2
-- title:
--   P2 M Global Theory Fib Van integral smul  95a312c2d03f: P2 M Global Theory Fib Van integral smul  95a312c2d03f
-- statement:
--   The P2 M Global Theory Fib Van integral smul  95a312c2d03f construction uses the P2 M Global Theory Fib Van integral smul  95a312c2d03f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullSecond.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullSecond.lean#L143-L146

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_65.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifferenceStatement
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullSecond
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
noncomputable section
open GlobalTheory GlobalTheory.FibVan
variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : HolAtlas M n)

theorem P2M_GlobalTheory_FibVan_integral_smul__95a312c2d03f (t : ℝ) {α : A.Fld} (hα : A.IsForm α) : A.integral ((t : ℂ) • α) = t * A.integral α := by sorry

alias «GlobalTheory».«FibVan».«integral_smul'» := P2M_GlobalTheory_FibVan_integral_smul__95a312c2d03f
