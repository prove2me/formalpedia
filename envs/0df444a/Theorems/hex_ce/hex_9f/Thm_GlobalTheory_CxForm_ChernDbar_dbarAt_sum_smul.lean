-- Prove2me | Theorems.hex_ce.hex_9f.Thm_GlobalTheory_CxForm_ChernDbar_dbarAt_sum_smul
-- name    : GlobalTheory.CxForm.ChernDbar.dbarAt_sum_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:33:06.500317+00:00
-- url     : https://prove2.me/theorems/ce9f6822-9a09-5806-a92f-f5c7283cfbda
-- title:
--   Chern Dbar: dbar At sum smul
-- statement:
--   The Chern Dbar construction uses the dbar At sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicDbarChernFormOfGramMatrixEqZero.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicDbarChernFormOfGramMatrixEqZero.lean#L38-L53

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_ff.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicDbarChernFormOfGramMatrixEqZero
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
open Set Matrix Filter Topology
open GlobalTheory.HermFrame GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.ChernDbar
variable {n : ℕ}

theorem GlobalTheory.CxForm.ChernDbar.dbarAt_sum_smul {ι : Type} [Fintype ι] {v : V n} {g : ι → V n → ℂ} (hg : ∀ p, DifferentiableAt ℝ (g p) v)
    (c : ι → Alt n) : dbarAt (fun x => ∑ p, g p x • c p) v =
      ∑ a, ∑ p, dbar (g p) v (coordVec a) • (dzb a * c p) := by sorry
