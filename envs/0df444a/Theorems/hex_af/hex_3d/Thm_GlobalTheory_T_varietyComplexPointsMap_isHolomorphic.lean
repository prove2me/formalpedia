-- Prove2me | Theorems.hex_af.hex_3d.Thm_GlobalTheory_T_varietyComplexPointsMap_isHolomorphic
-- name    : GlobalTheory.T.varietyComplexPointsMap_isHolomorphic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:05:09.710247+00:00
-- url     : https://prove2.me/theorems/af3d20d2-0efc-54e9-9cd6-7d20f140c0b9
-- title:
--   T: variety Complex Points Map is Holomorphic
-- statement:
--   The T construction uses the variety Complex Points Map is Holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VarietyComplexPointsMapIsHolomorphicStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VarietyComplexPointsMapIsHolomorphicStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ab.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VarietyComplexPointsMapIsHolomorphic
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_7c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VarietyComplexPointsMapIsHolomorphicStatement
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.varietyComplexPointsMap_isHolomorphic : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X Y : Var F) (f : Y.X ⟶ X.X) (hf : f ≫ X.str = Y.str), (atlas X σ).IsHolo (atlas Y σ) (ptMap σ f hf) := by sorry
