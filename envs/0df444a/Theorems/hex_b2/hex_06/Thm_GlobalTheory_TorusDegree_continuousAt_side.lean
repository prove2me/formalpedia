-- Prove2me | Theorems.hex_b2.hex_06.Thm_GlobalTheory_TorusDegree_continuousAt_side
-- name    : GlobalTheory.TorusDegree.continuousAt_side
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:47:08.745257+00:00
-- url     : https://prove2.me/theorems/b2061c1e-83a2-4fdf-888b-5046fb1a4e6c
-- title:
--   Torus Degree: continuous At side
-- statement:
--   The Torus Degree construction uses the continuous At side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicSectionContinuousLimit.lean#L31-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicSectionContinuousLimit.lean#L31-L71

import Mathlib
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimitStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuityStatement
import Definitions.hex_a6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicSectionContinuousLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.TorusDegree

theorem GlobalTheory.TorusDegree.continuousAt_side {B : Type} [TopologicalSpace B] (b₀ : B) {J : Type}
    (O : J → Set (B × ℝ × ℝ)) (s : J → B × ℝ × ℝ → ℂ) (K : Set (ℝ × ℝ)) (V : Set B)
    (hV : V ∈ nhds b₀) (r : B × ℝ × ℝ → ℂ) (hr0 : ∀ q ∈ V ×ˢ K, r q ≠ 0)
    (hr : ∀ i, ContinuousOn (fun q => s i q * r q) (O i ∩ V ×ˢ K))
    (hO : ∀ i, IsOpen (O i)) (hcov : ∀ q, ∃ i, q ∈ O i) (hs0 : ∀ i, ∀ q ∈ O i, s i q ≠ 0)
    (γ : B → ℝ × ℝ → ℂ) (hγc : ∀ b ∈ V, Continuous (γ b))
    (hγ : ∀ b ∈ V, ∀ v ∈ K, Complex.exp (γ b v) = r (b, v))
    (p₀ p₁ : ℝ → ℝ × ℝ) (hp₀ : Continuous p₀) (hp₁ : Continuous p₁)
    (hm₀ : ∀ t ∈ Icc (0 : ℝ) 1, p₀ t ∈ K) (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, p₁ t ∈ K)
    (A : B × ℝ × ℝ → ℂ) (hA : ∀ b, Continuous (fun v : ℝ × ℝ => A (b, v)))
    (hper : ∀ i b t, (b, p₀ t) ∈ O i → (b, p₁ t) ∈ O i)
    (hco : ∀ i b t, (b, p₀ t) ∈ O i → s i (b, p₀ t) = Complex.exp (A (b, p₀ t)) * s i (b, p₁ t)) :
    ContinuousAt (fun b => (A (b, p₀ 1) + γ b (p₀ 1) - γ b (p₁ 1))
      - (A (b, p₀ 0) + γ b (p₀ 0) - γ b (p₁ 0))) b₀ := by sorry
