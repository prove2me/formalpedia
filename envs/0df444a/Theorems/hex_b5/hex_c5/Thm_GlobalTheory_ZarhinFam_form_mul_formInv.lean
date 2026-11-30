-- Prove2me | Theorems.hex_b5.hex_c5.Thm_GlobalTheory_ZarhinFam_form_mul_formInv
-- name    : GlobalTheory.ZarhinFam.form_mul_formInv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:15:05.252807+00:00
-- url     : https://prove2.me/theorems/b5c570df-00a3-4e1b-b9ab-0fc159895eeb
-- title:
--   Zarhin Fam: form mul form Inv
-- statement:
--   The Zarhin Fam construction uses the form mul form Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormMulTransposeMulFormInvMem.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormMulTransposeMulFormInvMem.lean#L30-L37

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam

theorem GlobalTheory.ZarhinFam.form_mul_formInv {d : ℕ} (hd : 0 < d) : form d * formInv d = 1 := by sorry
