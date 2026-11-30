-- Prove2me | Theorems.hex_5a.hex_cf.Thm_GlobalTheory_PowerSumSmul_ext_fin
-- name    : GlobalTheory.PowerSumSmul.ext_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:21:22.803255+00:00
-- url     : https://prove2.me/theorems/5acf1292-6515-52ef-b290-ab24c77dbc2f
-- title:
--   Power Sum Smul: ext fin
-- statement:
--   The Power Sum Smul construction uses the ext fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L21-L21

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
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
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.PowerSumSmul.ext_fin (v : Fin N → ℝ) (k : Fin N) : ext v k = v k := by sorry
