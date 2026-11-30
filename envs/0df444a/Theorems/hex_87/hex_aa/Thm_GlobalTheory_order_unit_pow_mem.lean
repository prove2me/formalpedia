-- Prove2me | Theorems.hex_87.hex_aa.Thm_GlobalTheory_order_unit_pow_mem
-- name    : GlobalTheory.order_unit_pow_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:12.924487+00:00
-- url     : https://prove2.me/theorems/87aaa20d-8c2b-4462-bcfb-619cd224f8fc
-- title:
--   Global Theory: order unit pow mem
-- statement:
--   The Global Theory construction uses the order unit pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitPowerInOrder.lean#L28-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitPowerInOrder.lean#L28-L71

import Mathlib
import Definitions.hex_6b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.order_unit_pow_mem (K F : Type) [CommRing K] [IsDomain K] [Module.Finite ℤ K] [Field F]
    [NumberField F] [Algebra K F] [IsFractionRing K F] (u : (𝓞 F)ˣ) :
    ∃ e : ℕ, 0 < e ∧ ∃ a : Kˣ, algebraMap K F (a : K) = ((u : 𝓞 F) : F) ^ e := by sorry
