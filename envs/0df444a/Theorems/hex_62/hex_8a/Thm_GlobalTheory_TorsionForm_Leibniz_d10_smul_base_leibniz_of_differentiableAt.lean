-- Prove2me | Theorems.hex_62.hex_8a.Thm_GlobalTheory_TorsionForm_Leibniz_d10_smul_base_leibniz_of_differentiableAt
-- name    : GlobalTheory.TorsionForm.Leibniz.d10_smul_base_leibniz_of_differentiableAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:35:46.371896+00:00
-- url     : https://prove2.me/theorems/628ad919-20b4-4436-9a37-2fb2cec288a5
-- title:
--   Leibniz: d10 smul base leibniz of differentiable At
-- statement:
--   The Leibniz construction uses the d10 smul base leibniz of differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnBaseSmulLeibniz.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnBaseSmulLeibniz.lean#L25-L33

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

theorem GlobalTheory.TorsionForm.Leibniz.d10_smul_base_leibniz_of_differentiableAt {φ : E → ℂ} {σ : Pt E g → Ext m} {P : Pt E g}
    (hφ : DifferentiableAt ℝ φ P.1) (hσ : DifferentiableAt ℝ σ P) (v : Pt E g) :
    d10 (fun Q : Pt E g => φ Q.1 • σ Q) P v = φ P.1 • d10 σ P v + d10 φ P.1 v.1 • σ P := by sorry
