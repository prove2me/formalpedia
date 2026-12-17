-- Prove2me | Theorems.hex_9d.hex_e3.Thm_GlobalTheory_RingChain_MapDown_mk_eq_iff
-- name    : GlobalTheory.RingChain.MapDown.mk_eq_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:02:18.518479+00:00
-- url     : https://prove2.me/theorems/9de3aa1b-308f-57c5-8060-ed3be2993b93
-- title:
--   Map Down: mk eq iff
-- statement:
--   The Map Down construction uses the mk eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L42-L44

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_77.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBaseOf
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_InfAdeleCM_mk_eq_iff
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a1.hex_26.Thm_GlobalTheory_OneBasis_ShortSum_mk_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MapDown
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {h : ℕ}

theorem GlobalTheory.RingChain.MapDown.mk_eq_iff {P : Submodule A (Fin h → A)} (π : A) (x y : P) :
    (Submodule.Quotient.mk x : Qt P (baseOf π h)) = Submodule.Quotient.mk y ↔ ∀ i, π ∣ x.1 i - y.1 i := by sorry
