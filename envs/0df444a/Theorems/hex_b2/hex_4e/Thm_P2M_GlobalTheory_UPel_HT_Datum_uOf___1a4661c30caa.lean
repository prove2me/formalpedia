-- Prove2me | Theorems.hex_b2.hex_4e.Thm_P2M_GlobalTheory_UPel_HT_Datum_uOf___1a4661c30caa
-- name    : P2M_GlobalTheory_UPel_HT_Datum_uOf___1a4661c30caa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:38:04.664328+00:00
-- url     : https://prove2.me/theorems/b24efe46-2be8-5e05-991b-78dbac2d10b4
-- title:
--   P2 M Global Theory UPel HT Datum u Of   1a4661c30caa: P2 M Global Theory UPel HT Datum u Of   1a4661c30caa
-- statement:
--   The P2 M Global Theory UPel HT Datum u Of   1a4661c30caa construction uses the P2 M Global Theory UPel HT Datum u Of   1a4661c30caa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIntMulIntegral.lean#L194-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIntMulIntegral.lean#L194-L197

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Polynomial
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)

theorem P2M_GlobalTheory_UPel_HT_Datum_uOf___1a4661c30caa (r : ℚ_[p]) (hr : r ^ 2 - D.tr * r + D.nm = 0) :
    D.uOf r hr ⟨D.ω, IntermediateField.mem_adjoin_simple_self ℚ _⟩ = r := by sorry

alias «GlobalTheory».«UPel».«HT».«Datum».«uOf_ω» := P2M_GlobalTheory_UPel_HT_Datum_uOf___1a4661c30caa
