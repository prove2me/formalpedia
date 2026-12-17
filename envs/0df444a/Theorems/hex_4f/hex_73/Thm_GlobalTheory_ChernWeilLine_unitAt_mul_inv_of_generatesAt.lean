-- Prove2me | Theorems.hex_4f.hex_73.Thm_GlobalTheory_ChernWeilLine_unitAt_mul_inv_of_generatesAt
-- name    : GlobalTheory.ChernWeilLine.unitAt_mul_inv_of_generatesAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:14:05.452055+00:00
-- url     : https://prove2.me/theorems/4f73e6a5-2b68-59a6-9708-bd9b2581a1e4
-- title:
--   Chern Weil Line: unit At mul inv of generates At
-- statement:
--   The Chern Weil Line construction uses the unit At mul inv of generates At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMetricOnLineGram.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMetricOnLineGram.lean#L19-L27

import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open scoped Matrix ComplexOrder ContDiff
open GlobalTheory GlobalTheory.ChernWeilLine
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.ChernWeilLine.unitAt_mul_inv_of_generatesAt {Δ : Y.Dv} {x : Y.X} {f g : Y.Fn} (hf : Δ.GeneratesAt x f)
    (hg : Δ.GeneratesAt x g) : UnitAt x (f * g⁻¹) := by sorry
