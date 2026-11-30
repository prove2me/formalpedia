-- Prove2me | Theorems.hex_c0.hex_e6.Thm_GlobalTheory_CMVal_HatPlace_mem_iff_val
-- name    : GlobalTheory.CMVal.HatPlace.mem_iff_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:26:45.822673+00:00
-- url     : https://prove2.me/theorems/c0e62c53-5d36-5f80-b7e6-ba427470b7bb
-- title:
--   Hat Place: mem iff val
-- statement:
--   The Hat Place construction uses the mem iff val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompletedOrderIffPlacewise.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompletedOrderIffPlacewise.lean#L29-L36

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ab.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplit
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.CMVal.HatPlace.mem_iff_val {J : Ideal (𝓞 E)} (hJ : J ≠ ⊥) (b : 𝓞 E) :
    b ∈ J ↔ ∀ w : HeightOneSpectrum (𝓞 E), Valued.v (algebraMap E (Af E) (algebraMap (𝓞 E) E b) w) ≤
      WithZero.exp (-(multiplicity w.asIdeal J : ℤ)) := by sorry
