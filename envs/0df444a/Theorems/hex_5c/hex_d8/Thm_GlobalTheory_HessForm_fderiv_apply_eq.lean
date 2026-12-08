-- Prove2me | Theorems.hex_5c.hex_d8.Thm_GlobalTheory_HessForm_fderiv_apply_eq
-- name    : GlobalTheory.HessForm.fderiv_apply_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:05:36.225359+00:00
-- url     : https://prove2.me/theorems/5cd85f5f-7a23-5e37-bc12-8ebf5078d579
-- title:
--   Hess Form: fderiv apply eq
-- statement:
--   The Hess Form construction uses the fderiv apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L98-L103

import Mathlib
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
import Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivApplyEq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula GlobalTheory.HodgeDomain
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HessForm
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.HessForm.fderiv_apply_eq {F : Fl ι p q → ℝ} {x : Fl ι p q} (hF : ContDiffAt ℝ 2 F x) (a b : Fl ι p q) :
    fderiv ℝ (fun v => fderiv ℝ F v a) x b = hess F x b a := by sorry
