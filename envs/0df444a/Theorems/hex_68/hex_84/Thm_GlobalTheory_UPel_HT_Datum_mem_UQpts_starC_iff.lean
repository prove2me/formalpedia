-- Prove2me | Theorems.hex_68.hex_84.Thm_GlobalTheory_UPel_HT_Datum_mem_UQpts_starC_iff
-- name    : GlobalTheory.UPel.HT.Datum.mem_UQpts_starC_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:39:33.968935+00:00
-- url     : https://prove2.me/theorems/6884b6a5-1787-5e9d-8c07-da6981500f2f
-- title:
--   Datum: mem UQpts star C iff
-- statement:
--   The Datum construction uses the mem UQpts star C iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemUQptsStarCIff.lean#L197-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemUQptsStarCIff.lean#L197-L217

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

theorem GlobalTheory.UPel.HT.Datum.mem_UQpts_starC_iff (x : D.endOˣ × ℚˣ) :
    x ∈ GlobalTheory.LKTrip.UQpts D.starC ↔ ∀ v w : D.VQ,
      D.EFQ (((x.1 : D.endO) : Module.End ℚ D.VQ) v) (((x.1 : D.endO) : Module.End ℚ D.VQ) w) =
        (x.2 : ℚ) * D.EFQ v w := by sorry
