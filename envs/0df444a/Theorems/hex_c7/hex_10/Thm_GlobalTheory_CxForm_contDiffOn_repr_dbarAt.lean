-- Prove2me | Theorems.hex_c7.hex_10.Thm_GlobalTheory_CxForm_contDiffOn_repr_dbarAt
-- name    : GlobalTheory.CxForm.contDiffOn_repr_dbarAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:19:11.332369+00:00
-- url     : https://prove2.me/theorems/c710413e-8037-55a5-8899-3997d026ad18
-- title:
--   Cx Form: cont Diff On repr dbar At
-- statement:
--   The Cx Form construction uses the cont Diff On repr dbar At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnDbarCoefficients.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnDbarCoefficients.lean#L18-L28

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_50.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnDbarCoefficients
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
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.contDiffOn_repr_dbarAt {n : ℕ} {γ : V n → Alt n} {U : Set (V n)} (hU : IsOpen U)
    (hγ : ∀ S, ContDiffOn ℝ ∞ (fun v => (bas n).repr (γ v) S) U) (T : Finset (Fin (n + n))) :
    ContDiffOn ℝ ∞ (fun v => (bas n).repr (dbarAt γ v) T) U := by sorry
