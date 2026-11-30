-- Prove2me | Theorems.hex_c3.hex_c0.Thm_GlobalTheory_MaxCusp_fj_spec
-- name    : GlobalTheory.MaxCusp.fj_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:45:13.95712+00:00
-- url     : https://prove2.me/theorems/c3c070c1-b44f-5351-b674-3476865037ad
-- title:
--   Max Cusp: fj spec
-- statement:
--   The Max Cusp construction uses the fj spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L276-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L276-L336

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

theorem GlobalTheory.MaxCusp.fj_spec {u : Fin d → Fin r → E} (hu : ∀ i k, herm X.Gm (u i) (u k) = 0)
    (hmem : ∀ i, u i ∈ X.Λ) {a : Fin d → E} (ha : ∑ i, a i • u i ∈ X.Λ) (ν : X.Ψ → ℝ)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    (∀ χ, fz X.toData u X.g χ (X.fj la (∑ i, a i • u i) ν P) x =
      if ∀ τ, (chiAt X.toData χ (embC X.toData a) τ).re = ν τ then fz X.toData u X.g χ P x
      else 0) ∧
    ((∀ b, IsHerm b → X.fj la (∑ i, a i • u i) ν P (Zb X.toData u b x) = 0) ↔
      ∀ χ, IsHerm χ → IsFreqZ X.toData X.g χ →
        (∀ τ, (chiAt X.toData χ (embC X.toData a) τ).re = ν τ) → fz X.toData u X.g χ P x = 0) := by sorry
