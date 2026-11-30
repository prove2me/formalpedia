-- Prove2me | Theorems.hex_b8.hex_a6.Thm_GlobalTheory_CurvRemainder_proj_eq
-- name    : GlobalTheory.CurvRemainder.proj_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:38:56.833542+00:00
-- url     : https://prove2.me/theorems/b8a68d2d-e5bf-43cd-aabb-18a243533d89
-- title:
--   Curv Remainder: proj eq
-- statement:
--   The Curv Remainder construction uses the proj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L38-L54

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]

theorem GlobalTheory.CurvRemainder.proj_eq {P₀ P : Matrix n n ℂ} (h₀ : P₀.IsHermitian) (h₁ : P.IsHermitian) {σ : ℝ}
    {X p q : n → ℂ}
    (h : ∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X w
      = ((1 - σ : ℝ) : ℂ) * form P₀ p w + (σ : ℂ) * form P q w) (u : n → ℂ) :
    (1 - σ) * (form P₀ p p).re + σ * (form P q q).re
        - (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X X).re
      = (1 - σ) * (form P₀ (p - u) (p - u)).re + σ * (form P (q - u) (q - u)).re
        - (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) (X - u) (X - u)).re := by sorry
