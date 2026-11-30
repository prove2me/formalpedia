-- Prove2me | Theorems.hex_61.hex_fa.Thm_GlobalTheory_CenOrderIso_toLocal_injective
-- name    : GlobalTheory.CenOrderIso.toLocal_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:33.973127+00:00
-- url     : https://prove2.me/theorems/61fac239-fc68-589c-9b56-f667a264d652
-- title:
--   Cen Order Iso: to Local injective
-- statement:
--   The Cen Order Iso construction uses the to Local injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingOfIntegersTensorPadicEquivAdjoin.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingOfIntegersTensorPadicEquivAdjoin.lean#L19-L42

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_66.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingOfIntegersTensorPadicEquivAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKInvGood
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CenOrderIso

theorem GlobalTheory.CenOrderIso.toLocal_injective (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Injective (toLocal F ℓ) := by sorry
