-- Prove2me | Theorems.hex_75.hex_96.Thm_GlobalTheory_TorusRoot_exists_root_one
-- name    : GlobalTheory.TorusRoot.exists_root_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T00:13:05.300807+00:00
-- url     : https://prove2.me/theorems/759674c4-37ab-4386-90b4-6ff60c7167d9
-- title:
--   Torus Root: exists root one
-- statement:
--   The Torus Root construction uses the exists root one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPthRootTorusPointNilpotentAugmentedExt.lean#L7-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPthRootTorusPointNilpotentAugmentedExt.lean#L7-L84

import Mathlib
import Definitions.hex_fc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPthRootTorusPointNilpotentAugmentedExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TorusRoot

theorem GlobalTheory.TorusRoot.exists_root_one (Ω : Type) [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]
    (A : Type) [CommRing A] [Algebra Ω A] (π : A →ₐ[Ω] Ω) (hπ : IsNilpotent (RingHom.ker π))
    (a : Aˣ) (ha : π a.val = 1) :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra Ω A') (f : A →ₐ[Ω] A') (π' : A' →ₐ[Ω] Ω)
      (s : A'ˣ), Function.Injective f ∧ π'.comp f = π ∧ IsNilpotent (RingHom.ker π') ∧
      π' s.val = 1 ∧ s ^ p = Units.map (f : A →* A') a := by sorry
