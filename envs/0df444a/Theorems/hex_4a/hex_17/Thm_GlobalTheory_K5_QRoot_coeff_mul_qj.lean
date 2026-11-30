-- Prove2me | Theorems.hex_4a.hex_17.Thm_GlobalTheory_K5_QRoot_coeff_mul_qj
-- name    : GlobalTheory.K5.QRoot.coeff_mul_qj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:49:58.102529+00:00
-- url     : https://prove2.me/theorems/4a17e31c-a298-4c59-af3b-928bba5a691e
-- title:
--   QRoot: coeff mul qj
-- statement:
--   The QRoot construction uses the coeff mul qj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L59-L62

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

theorem GlobalTheory.K5.QRoot.coeff_mul_qj (x : Lau p) (j r : ℤ) : (x * HahnSeries.single j (1 : ℤ_[p])).coeff r = x.coeff (r - j) := by sorry
