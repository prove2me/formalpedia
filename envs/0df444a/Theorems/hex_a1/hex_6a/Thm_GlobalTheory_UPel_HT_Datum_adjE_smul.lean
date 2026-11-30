-- Prove2me | Theorems.hex_a1.hex_6a.Thm_GlobalTheory_UPel_HT_Datum_adjE_smul
-- name    : GlobalTheory.UPel.HT.Datum.adjE_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:39:49.657216+00:00
-- url     : https://prove2.me/theorems/a16a1981-309a-52bd-869a-679ca004a90d
-- title:
--   Datum: adj E smul
-- statement:
--   The Datum construction uses the adj E smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemUQptsStarCIff.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemUQptsStarCIff.lean#L102-L103

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)

theorem GlobalTheory.UPel.HT.Datum.adjE_smul (q : ℚ) (g : Module.End ℚ D.VQ) : D.adjE (q • g) = q • D.adjE g := by sorry
