-- Prove2me | Theorems.hex_75.hex_9f.Thm_GlobalTheory_TorsionForm_Leibniz_d01_smul_base_leibniz_of_differentiableAt
-- name    : GlobalTheory.TorsionForm.Leibniz.d01_smul_base_leibniz_of_differentiableAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:19.631071+00:00
-- url     : https://prove2.me/theorems/759f880c-c859-42d8-ac55-dfc19f3e7451
-- title:
--   Leibniz: d01 smul base leibniz of differentiable At
-- statement:
--   The Leibniz construction uses the d01 smul base leibniz of differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnBaseSmulLeibniz.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnBaseSmulLeibniz.lean#L35-L42

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g m : ℕ}

theorem GlobalTheory.TorsionForm.Leibniz.d01_smul_base_leibniz_of_differentiableAt {φ : E → ℂ} {σ : Pt E g → Ext m} {P : Pt E g}
    (hφ : DifferentiableAt ℝ φ P.1) (hσ : DifferentiableAt ℝ σ P) (v : Pt E g) :
    d01 (fun Q : Pt E g => φ Q.1 • σ Q) P v = φ P.1 • d01 σ P v + d01 φ P.1 v.1 • σ P := by sorry
