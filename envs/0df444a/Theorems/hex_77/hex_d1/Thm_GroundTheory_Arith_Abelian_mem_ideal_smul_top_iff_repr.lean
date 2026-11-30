-- Prove2me | Theorems.hex_77.hex_d1.Thm_GroundTheory_Arith_Abelian_mem_ideal_smul_top_iff_repr
-- name    : GroundTheory.Arith.Abelian.mem_ideal_smul_top_iff_repr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:59:30.010821+00:00
-- url     : https://prove2.me/theorems/77d18e56-1f3c-4de1-8447-c4be8844bcaa
-- title:
--   Abelian: mem ideal smul top iff repr
-- statement:
--   The Abelian construction uses the mem ideal smul top iff repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/CompleteIntegralClosure.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/CompleteIntegralClosure.lean#L18-L31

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

theorem GroundTheory.Arith.Abelian.mem_ideal_smul_top_iff_repr (b : Module.Basis ι R M) (J : Ideal R) (x : M) :
    x ∈ (J • ⊤ : Submodule R M) ↔ ∀ i, b.repr x i ∈ J := by sorry
