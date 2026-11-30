-- Prove2me | Theorems.hex_d6.hex_45.Thm_UpperTheory_V_AlgebraTools_isQuasiRegularSeq_of_tower
-- name    : UpperTheory.V.AlgebraTools.isQuasiRegularSeq_of_tower
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:45.196363+00:00
-- url     : https://prove2.me/theorems/d6458a51-e4c2-42d5-b34c-29e802a55c4e
-- title:
--   Algebra Tools: is Quasi Regular Seq of tower
-- statement:
--   The Algebra Tools construction uses the is Quasi Regular Seq of tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/QRegTower.lean#L7-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/QRegTower.lean#L7-L29

import Mathlib
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_84.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.isQuasiRegularSeq_of_tower :
    ∀ (R σ : Type) [CommRing R] [Finite σ] (y : σ → R) (M : Type) [AddCommGroup M] [Module R M] (P : ℕ → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] (q : ∀ k, M →ₗ[R] P k),
      (∀ k, Function.Surjective (q k)) → (∀ k, LinearMap.ker (q k) = Ideal.span (Set.range y) ^ k • ⊤) →
      (∀ a k, a < k → QRegAt (P k) y ⊥ a) → GlobalTheory.IsQuasiRegularSeq M y := by sorry
