-- Prove2me | Theorems.hex_76.hex_91.Thm_GlobalTheory_CxForm_DbarLocStokes_dbarAt_eq_zero_of_eventually
-- name    : GlobalTheory.CxForm.DbarLocStokes.dbarAt_eq_zero_of_eventually
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:35:58.65292+00:00
-- url     : https://prove2.me/theorems/76919adf-1f46-5446-ac98-2c8499bbb0ae
-- title:
--   Dbar Loc Stokes: dbar At eq zero of eventually
-- statement:
--   The Dbar Loc Stokes construction uses the dbar At eq zero of eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarCutoffMulFormEqZeroLocalStokes.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarCutoffMulFormEqZeroLocalStokes.lean#L21-L32

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqEuclideanIntegralOfSupportInChartStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralReTopDegreeDensityDbarEqZeroStatement
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarCutoffMulFormEqZeroLocalStokes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DbarLocStokes
open GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas

theorem GlobalTheory.CxForm.DbarLocStokes.dbarAt_eq_zero_of_eventually {n : ℕ} {F : V n → Alt n} {v : V n} (h : F =ᶠ[𝓝 v] fun _ => 0) :
    dbarAt F v = 0 := by sorry
