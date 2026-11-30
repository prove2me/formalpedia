-- Prove2me | Theorems.hex_6e.hex_74.Thm_GlobalTheory_T_algebra_action_bundle_filtration_step
-- name    : GlobalTheory.T.algebra_action_bundle_filtration_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:26:19.942395+00:00
-- url     : https://prove2.me/theorems/6e740f1f-9b5c-5778-b750-e48085d439d1
-- title:
--   T: algebra action bundle filtration step
-- statement:
--   The T construction uses the algebra action bundle filtration step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlgebraActionBundleFiltrationStepStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlgebraActionBundleFiltrationStepStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStep
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algebra_action_bundle_filtration_step : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (L : C.I → AddSubgroup V) (k A : Type) [Field k] [Algebra k K] [CommRing A] [Algebra k A] (τ : A →+* Module.End K V) (r : ℕ) (χ : A →ₐ[k] k) (J₁ J : Ideal A) (t : A) (l : A →ₗ[k] k), IsBun C L → (∀ a, IsHom C L L (τ a)) → (∀ (c : k) (x : V), τ (algebraMap k A c) x = algebraMap k K c • x) → (∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) → (∀ i, FreeAt C k τ L r i) → J₁ ≤ J → t ∈ J → (∀ a ∈ J, ∃ c : k, a - algebraMap k A c * t ∈ J₁) → (∀ a ∈ RingHom.ker χ, a * t ∈ J₁) → (∀ a ∈ J₁, l a = 0) → l t = 1 → subDeg C L (idealV τ J) = subDeg C L (idealV τ J₁) + deg C (quot C L (idealV τ (RingHom.ker χ))) := by sorry
