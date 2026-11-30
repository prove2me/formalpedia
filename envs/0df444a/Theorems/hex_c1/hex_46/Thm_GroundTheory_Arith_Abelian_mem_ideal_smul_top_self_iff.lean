-- Prove2me | Theorems.hex_c1.hex_46.Thm_GroundTheory_Arith_Abelian_mem_ideal_smul_top_self_iff
-- name    : GroundTheory.Arith.Abelian.mem_ideal_smul_top_self_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:59:19.826207+00:00
-- url     : https://prove2.me/theorems/c146e735-69b0-5b49-ae4a-1c770e18a30b
-- title:
--   Abelian: mem ideal smul top self iff
-- statement:
--   The Abelian construction uses the mem ideal smul top self iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/CompleteIntegralClosure.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/CompleteIntegralClosure.lean#L14-L16

import Mathlib
import Definitions.hex_02.hex_58.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_CompleteIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]

theorem GroundTheory.Arith.Abelian.mem_ideal_smul_top_self_iff (J : Ideal R) (a : R) :
    a ∈ (J • ⊤ : Submodule R R) ↔ a ∈ J := by sorry
