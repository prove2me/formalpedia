-- Prove2me | Theorems.hex_a5.hex_58.Thm_GlobalTheory_T_weighted_integral_of_continuous
-- name    : GlobalTheory.T.weighted_integral_of_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:11:28.583317+00:00
-- url     : https://prove2.me/theorems/a558817a-1453-576e-bb87-a56ec9849acd
-- title:
--   T: weighted integral of continuous
-- statement:
--   The T construction uses the weighted integral of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralOfContinuousStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralOfContinuousStatement.lean#L10-L12

import Mathlib
import Definitions.hex_7b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralOfContinuous
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralOfContinuousStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weighted_integral_of_continuous : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (n : ℕ) (A : HolAtlas M n) (g : M → ℝ),
    Continuous g → ∀ ψ : A.Fld, A.IsForm ψ → A.integral (A.fn g * ψ) = wInt A g ψ := by sorry
