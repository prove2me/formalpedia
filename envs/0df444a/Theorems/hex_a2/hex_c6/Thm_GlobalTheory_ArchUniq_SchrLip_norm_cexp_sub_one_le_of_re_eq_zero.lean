-- Prove2me | Theorems.hex_a2.hex_c6.Thm_GlobalTheory_ArchUniq_SchrLip_norm_cexp_sub_one_le_of_re_eq_zero
-- name    : GlobalTheory.ArchUniq.SchrLip.norm_cexp_sub_one_le_of_re_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:22:38.701548+00:00
-- url     : https://prove2.me/theorems/a2c60064-05dd-52bd-b232-bb9ab19a01ab
-- title:
--   Schr Lip: norm cexp sub one le of re eq zero
-- statement:
--   The Schr Lip construction uses the norm cexp sub one le of re eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L80-L85

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.ArchUniq.SchrLip.norm_cexp_sub_one_le_of_re_eq_zero (w : ℂ) (hw : w.re = 0) : ‖Complex.exp w - 1‖ ≤ ‖w‖ := by sorry
