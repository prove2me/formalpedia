-- Prove2me | Theorems.hex_c1.hex_f5.Thm_GlobalTheory_CxForm_dbarAt_congr
-- name    : GlobalTheory.CxForm.dbarAt_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:25:34.248476+00:00
-- url     : https://prove2.me/theorems/c1f55caa-1f12-5894-8d9f-6b832597f591
-- title:
--   Cx Form: dbar At congr
-- statement:
--   The Cx Form construction uses the dbar At congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormDbar.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormDbar.lean#L18-L26

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_64.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnDbarCoefficientsStatement
import Definitions.hex_5c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibnizStatement
import Definitions.hex_76.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCompHolomorphicStatement
import Definitions.hex_39.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtPullbackFormStatement
import Definitions.hex_4b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZeroStatement
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormDbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
open Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate ContDiff
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.dbarAt_congr {n : ℕ} {γ δ : V n → Alt n} {v : V n} (h : γ =ᶠ[𝓝 v] δ) :
    dbarAt γ v = dbarAt δ v := by sorry
