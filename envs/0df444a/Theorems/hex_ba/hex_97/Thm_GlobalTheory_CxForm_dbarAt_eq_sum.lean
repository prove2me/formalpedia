-- Prove2me | Theorems.hex_ba.hex_97.Thm_GlobalTheory_CxForm_dbarAt_eq_sum
-- name    : GlobalTheory.CxForm.dbarAt_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:25:35.600692+00:00
-- url     : https://prove2.me/theorems/ba97516c-82ee-57a7-ad65-49e4632e9416
-- title:
--   Cx Form: dbar At eq sum
-- statement:
--   The Cx Form construction uses the dbar At eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormDbar.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormDbar.lean#L28-L31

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

theorem GlobalTheory.CxForm.dbarAt_eq_sum {n : ℕ} (β : V n → Alt n) (w : V n) :
    dbarAt β w = ∑ S, (∑ b, GlobalTheory.dbar (fun y => (bas n).repr (β y) S) w (coordVec b) • dzb b) * bas n S := by sorry
