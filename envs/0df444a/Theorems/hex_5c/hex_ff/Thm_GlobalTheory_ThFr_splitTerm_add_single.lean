-- Prove2me | Theorems.hex_5c.hex_ff.Thm_GlobalTheory_ThFr_splitTerm_add_single
-- name    : GlobalTheory.ThFr.splitTerm_add_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:31:20.791421+00:00
-- url     : https://prove2.me/theorems/5cff4451-f149-50f5-97c4-6d17fe3e5504
-- title:
--   Th Fr: split Term add single
-- statement:
--   The Th Fr construction uses the split Term add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L536-L552
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L536-L552

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
  (idx : Fin g ≃ X.Ψ × Fin r)
variable {X bas} (hs : IsSympl X bas)
include hs

theorem GlobalTheory.ThFr.splitTerm_add_single {n : ℕ} (a b : Fin n → Fin g → ℝ) {y : Frame X.Ψ r} (hy : y ∈ X.dom)
    (m : Fin n → Fin g → ℤ) {d : Fin g → ℂ} (hd : splitMat X bas idx y *ᵥ d = 0)
    (hm : ∀ k, ((fun i => (m k i : ℂ)) + fun i => (a k i : ℂ)) ⬝ᵥ hMat X bas idx y *ᵥ d = 0)
    (k : Fin n) (z : Fin n → Fin g → ℂ) (t : ℂ) :
    splitTerm X bas idx a b y m (z + t • (Pi.single k d : Fin n → Fin g → ℂ)) =
      splitTerm X bas idx a b y m z := by sorry
