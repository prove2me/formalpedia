-- Prove2me | Theorems.hex_9f.hex_8a.Thm_GlobalTheory_CMVal_HatPlace_isOpen_integral
-- name    : GlobalTheory.CMVal.HatPlace.isOpen_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:36:32.986318+00:00
-- url     : https://prove2.me/theorems/9f8ad669-3e90-5a91-ac01-d94b93051777
-- title:
--   Hat Place: is Open integral
-- statement:
--   The Hat Place construction uses the is Open integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompletedOrderIffPlacewise.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompletedOrderIffPlacewise.lean#L14-L16

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ab.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplit
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Theorems.hex_70.hex_83.Thm_GlobalTheory_AdLat_OpenLat_isOpen_integral
import Theorems.hex_3b.hex_14.Thm_GlobalTheory_IntegralNeighbourhoodZero_isOpen_integral
import Theorems.hex_42.hex_48.Thm_GlobalTheory_IntegralOpen_isOpen_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.HatPlace
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.HatPlace.isOpen_integral : IsOpen {y : Af E | ∀ w, Valued.v (y w) ≤ 1} := by sorry
