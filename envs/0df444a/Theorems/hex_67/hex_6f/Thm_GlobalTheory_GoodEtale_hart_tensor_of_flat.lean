-- Prove2me | Theorems.hex_67.hex_6f.Thm_GlobalTheory_GoodEtale_hart_tensor_of_flat
-- name    : GlobalTheory.GoodEtale.hart_tensor_of_flat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:56.045225+00:00
-- url     : https://prove2.me/theorems/676f2b83-7e99-599f-9cc1-a6fb10fac369
-- title:
--   Good Etale: hart tensor of flat
-- statement:
--   The Good Etale construction uses the hart tensor of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HartTensorOfFlat.lean#L31-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HartTensorOfFlat.lean#L31-L80

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_a4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HartTensorOfFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory.HartFlatBaseChange

theorem GlobalTheory.GoodEtale.hart_tensor_of_flat : ∀ (A R M O : Type) [CommRing A] [IsNoetherianRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module R M] [CommRing O] [Algebra R O] [Algebra A O] [IsScalarTower A R O]
    [Module.Flat R O], GlobalTheory.GoodEtale.Hart A R M → GlobalTheory.GoodEtale.Hart A O (O ⊗[R] M) := by sorry
