-- Prove2me | Theorems.hex_c1.hex_10.Thm_GlobalTheory_T_schwartzSubmodule_eq_top_of_gaussian_mem_derivStable
-- name    : GlobalTheory.T.schwartzSubmodule_eq_top_of_gaussian_mem_derivStable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:48:28.844466+00:00
-- url     : https://prove2.me/theorems/c110d859-e881-5be6-add0-0a7611f175c2
-- title:
--   T: schwartz Submodule eq top of gaussian mem deriv Stable
-- statement:
--   The T construction uses the schwartz Submodule eq top of gaussian mem deriv Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleEqTopOfGaussianMemDerivStableStatement.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleEqTopOfGaussianMemDerivStableStatement.lean#L5-L11

import Mathlib
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleEqTopOfGaussianMemDerivStable
import Mathlib
import Definitions.hex_6d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleEqTopOfGaussianMemDerivStableStatement
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartzSubmodule_eq_top_of_gaussian_mem_derivStable : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : Submodule ℂ (SchwartzMap V ℂ))
    (g : SchwartzMap V ℂ) (Q : V →L[ℝ] V →L[ℝ] ℂ) (c : ℝ), 0 < c → (∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re) →
    (∀ x, g x = Complex.exp (-(Q x x))) → g ∈ N →
    (∀ (v : V) (f f₁ : SchwartzMap V ℂ), f ∈ N → (∀ x, f₁ x = fderiv ℝ (⇑f) x v) → f₁ ∈ N) →
    (∀ (ℓ : V →L[ℝ] ℝ) (f f₁ : SchwartzMap V ℂ), f ∈ N → (∀ x, f₁ x = (ℓ x : ℂ) * f x) → f₁ ∈ N) →
    Dense (N : Set (SchwartzMap V ℂ)) := by sorry
