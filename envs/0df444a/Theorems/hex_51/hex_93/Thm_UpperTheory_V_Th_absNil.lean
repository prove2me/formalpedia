-- Prove2me | Theorems.hex_51.hex_93.Thm_UpperTheory_V_Th_absNil
-- name    : UpperTheory.V.Th.absNil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:29.50505+00:00
-- url     : https://prove2.me/theorems/5193a386-edf9-42e2-98cd-66b529deb42e
-- title:
--   Th: abs Nil
-- statement:
--   The Th construction uses the abs Nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NilpotentHeckeOperators/AbsNil.lean#L99-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NilpotentHeckeOperators/AbsNil.lean#L99-L169

import Mathlib
import Definitions.hex_02.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NilpotentHeckeOperators_AbsNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.V.Th.absNil :
    ∀ (T W κ : Type) [CommGroup T] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (θ : T →* (Module.End ℂ W)ˣ) (t : κ ⊕ κ → T) (act : MvPolynomial (κ ⊕ κ) ℂ →ₐ[ℂ] Module.End ℂ W), (∀ a, act (MvPolynomial.X a) = θ (t a)) → (∀ a, ∃ m : ℕ, 0 < m ∧ θ (t (.inr a)) ^ m = 1) → ∀ (N : ℕ), Module.finrank ℂ W ≤ N → ∀ F : MvPolynomial (κ ⊕ κ) ℂ, (∀ χ : T →* ℂˣ, (⨅ s, Module.End.maxGenEigenspace (θ s : Module.End ℂ W) (χ s : ℂ)) ≠ ⊥ → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (φ : MvPolynomial (κ ⊕ κ) ℂ →ₐ[ℂ] S), (∀ a, (φ (MvPolynomial.X (.inl a)) - algebraMap ℂ S (χ (t (.inl a)) : ℂ)) ^ N = 0) → (∀ a, φ (MvPolynomial.X (.inr a)) = algebraMap ℂ S (χ (t (.inr a)) : ℂ)) → φ F = 0) → act F = 0 := by sorry
