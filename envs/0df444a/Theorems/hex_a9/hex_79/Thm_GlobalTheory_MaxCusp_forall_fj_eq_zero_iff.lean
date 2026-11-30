-- Prove2me | Theorems.hex_a9.hex_79.Thm_GlobalTheory_MaxCusp_forall_fj_eq_zero_iff
-- name    : GlobalTheory.MaxCusp.forall_fj_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:46:43.911494+00:00
-- url     : https://prove2.me/theorems/a9792ada-19da-4673-b5a1-bc203678d42f
-- title:
--   Max Cusp: forall fj eq zero iff
-- statement:
--   The Max Cusp construction uses the forall fj eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L353-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L353-L368

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : DataX E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (hP : X.IsSec la P)
  (hχ : ∀ γ ∈ X.Γ, (∀ v ∈ X.Λ, ∃ y ∈ X.Λ,
    Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) v - v = (X.g : E) • y) → X.χ la γ = 1)
include hP hχ

theorem GlobalTheory.MaxCusp.forall_fj_eq_zero_iff (S : Set (X.Ψ → ℝ)) :
    (∀ ξ, X.IsIso ξ → ∀ ν ∈ S, ∀ x ∈ X.dom, X.fj la ξ ν P x = 0) ↔
      ∀ (d : ℕ) (u : Fin d → Fin r → E), IsMaximal X.toData u →
        ∀ χ, IsHerm χ → IsFreqZ X.toData X.g χ →
          (∃ a : Fin d → E, ∑ i, a i • u i ∈ X.Λ ∧ ∑ i, a i • u i ≠ 0 ∧
            (fun τ => (chiAt X.toData χ (embC X.toData a) τ).re) ∈ S) →
          ∀ x ∈ X.dom, fz X.toData u X.g χ P x = 0 := by sorry
