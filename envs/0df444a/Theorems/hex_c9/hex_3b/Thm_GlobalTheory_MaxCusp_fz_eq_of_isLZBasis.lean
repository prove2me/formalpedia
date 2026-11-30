-- Prove2me | Theorems.hex_c9.hex_3b.Thm_GlobalTheory_MaxCusp_fz_eq_of_isLZBasis
-- name    : GlobalTheory.MaxCusp.fz_eq_of_isLZBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:52.791755+00:00
-- url     : https://prove2.me/theorems/c93b6310-a8f1-5ab8-b502-27b2cc976f37
-- title:
--   Max Cusp: fz eq of is LZBasis
-- statement:
--   The Max Cusp construction uses the fz eq of is LZBasis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L205-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L205-L221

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
variable (X : Data E r)

theorem GlobalTheory.MaxCusp.fz_eq_of_isLZBasis {u : Fin d → Fin r → E} (hu : ∀ i k, herm X.Gm (u i) (u k) = 0) {g : ℕ}
    (hg : 0 < g) {G : Frame X.Ψ r → ℂ} (hG : ∀ b ∈ LZ X d g, ∀ x ∈ X.dom, G (Zb X u b x) = G x)
    {ω : Fin (d * d * Fintype.card X.Ψ) → X.Ψ → Fin d → Fin d → ℂ} (hω : IsLZBasis X g ω)
    {χ : X.Ψ → Fin d → Fin d → ℂ} (h1 : IsHerm χ) (h2 : IsFreqZ X g χ)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    fz X u g χ G x =
      ∫ t in Set.pi Set.univ (fun _ : Fin (d * d * Fintype.card X.Ψ) => Set.Icc (0 : ℝ) 1),
        G (Zb X u (∑ j, (t j : ℂ) • ω j) x) *
          cexp (-(4 * Real.pi * I) * pairR X χ (∑ j, (t j : ℂ) • ω j)) := by sorry
