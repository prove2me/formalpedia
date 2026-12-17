-- Prove2me | Theorems.hex_50.hex_15.Thm_GlobalTheory_CurvInterp_form_dualGram_le
-- name    : GlobalTheory.CurvInterp.form_dualGram_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:53:23.407756+00:00
-- url     : https://prove2.me/theorems/5015de5f-b75d-578a-82ab-c87af4c9f1c6
-- title:
--   Curv Interp: form dual Gram le
-- statement:
--   The Curv Interp construction uses the form dual Gram le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L75-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L75-L112

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CurvInterp.form_dualGram_le {M M' : Matrix n n ℂ} (hM : M.PosDef) (hM' : M'.PosDef) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ y, (form M' y y).re ≤ c * (form M y y).re) (u : n → ℂ) :
    (form (dualGram M) u u).re ≤ c * (form (dualGram M') u u).re := by sorry
