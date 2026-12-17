-- Prove2me | Theorems.hex_70.hex_df.Thm_GlobalTheory_MixDens_BcMatForm_trace_secondForm_sum
-- name    : GlobalTheory.MixDens.BcMatForm.trace_secondForm_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:23:35.226403+00:00
-- url     : https://prove2.me/theorems/70df5112-7387-5338-a6f0-9aa1235d0d6a
-- title:
--   Bc Mat Form: trace second Form sum
-- statement:
--   The Bc Mat Form construction uses the trace second Form sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernMatrixIsForm.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernMatrixIsForm.lean#L34-L45

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_cf.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernMatrixIsForm
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixDens GlobalTheory.MixDens.BcMatForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
  (K : E → Matrix (m ⊕ l) (m ⊕ l) ℂ) (z : E)

theorem GlobalTheory.MixDens.BcMatForm.trace_secondForm_sum {ι : Type} [Fintype ι] (x y : ι → ℂ) (u : ι → E) :
    (secondForm K z (∑ a, x a • u a) * secondFormAdj K z (∑ b, y b • u b)).trace =
      ∑ a, ∑ b, x a * star (y b) * (secondForm K z (u a) * secondFormAdj K z (u b)).trace := by sorry
