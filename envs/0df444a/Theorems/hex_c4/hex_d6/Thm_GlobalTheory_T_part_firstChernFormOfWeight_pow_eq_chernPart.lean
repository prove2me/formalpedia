-- Prove2me | Theorems.hex_c4.hex_d6.Thm_GlobalTheory_T_part_firstChernFormOfWeight_pow_eq_chernPart
-- name    : GlobalTheory.T.part_firstChernFormOfWeight_pow_eq_chernPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:27:45.741597+00:00
-- url     : https://prove2.me/theorems/c4d629c2-b185-5fd0-bb66-3ccc985c9f12
-- title:
--   T: part first Chern Form Of Weight pow eq chern Part
-- statement:
--   The T construction uses the part first Chern Form Of Weight pow eq chern Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartFirstChernFormOfWeightPowEqChernPartStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartFirstChernFormOfWeightPowEqChernPartStatement.lean#L11-L12

import Mathlib
import Definitions.hex_17.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartFirstChernFormOfWeightPowEqChernPart
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_a1.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartFirstChernFormOfWeightPowEqChernPartStatement
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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

theorem GlobalTheory.T.part_firstChernFormOfWeight_pow_eq_chernPart : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (L : LB X.X) (ψ : Weight X.str σ L), ψ.IsCInf → ∀ ε : ℤˣ, (atlas X σ).part (fld (atlas X σ) (c1W ψ ^ X.dim)) ε = ψ.chernPart X.dim ε := by sorry
