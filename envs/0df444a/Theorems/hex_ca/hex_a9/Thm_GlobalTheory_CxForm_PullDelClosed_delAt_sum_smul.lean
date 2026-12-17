-- Prove2me | Theorems.hex_ca.hex_a9.Thm_GlobalTheory_CxForm_PullDelClosed_delAt_sum_smul
-- name    : GlobalTheory.CxForm.PullDelClosed.delAt_sum_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:38:54.209533+00:00
-- url     : https://prove2.me/theorems/caa99585-69fe-506c-8637-8c6f1feae84f
-- title:
--   Pull Del Closed: del At sum smul
-- statement:
--   The Pull Del Closed construction uses the del At sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelOperatorDbarOperatorPullbackConstantFormHolom.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelOperatorDbarOperatorPullbackConstantFormHolom.lean#L18-L33

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZero
import Definitions.hex_57.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorDbarOperatorPullbackConstantFormHolom
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.PullDelClosed
open GlobalTheory.CxForm.FormMul GlobalTheory.CxForm.PullClosed
variable {n m : ℕ}

theorem GlobalTheory.CxForm.PullDelClosed.delAt_sum_smul {ι : Type} [Fintype ι] {v : V n} {f : ι → V n → ℂ} (e : ι → Alt n)
    (hf : ∀ i, DifferentiableAt ℝ (f i) v) :
    delAt (fun x => ∑ i, f i x • e i) v = ∑ a, ∑ i, del (f i) v (coordVec a) • (dz a * e i) := by sorry
