-- Prove2me | Theorems.hex_7f.hex_05.Thm_GlobalTheory_CxForm_PullClosed_sum_symm_dzb
-- name    : GlobalTheory.CxForm.PullClosed.sum_symm_dzb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:21:22.124783+00:00
-- url     : https://prove2.me/theorems/7f05772a-ec57-5cc0-8c2e-0167f25b3f44
-- title:
--   Pull Closed: sum symm dzb
-- statement:
--   The Pull Closed construction uses the sum symm dzb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPullbackHolomorphicZero.lean#L67-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPullbackHolomorphicZero.lean#L67-L92

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.PullClosed
open GlobalTheory.CxForm.FormMul
variable {n m : ℕ}
open Set Filter Topology
open scoped ComplexConjugate ContDiff
set_option autoImplicit false
variable {n m : ℕ}

theorem GlobalTheory.CxForm.PullClosed.sum_symm_dzb {s : Fin n → Fin n → ℂ}
    (hs : ∀ a c, s a c = s c a) :
    ∑ a, ∑ c, s a c • (_root_.GlobalTheory.CxForm.dzb a * _root_.GlobalTheory.CxForm.dzb c :
      _root_.GlobalTheory.CxForm.Alt n) = 0 := by sorry
