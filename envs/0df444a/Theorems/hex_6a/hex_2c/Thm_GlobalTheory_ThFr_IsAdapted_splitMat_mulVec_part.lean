-- Prove2me | Theorems.hex_6a.hex_2c.Thm_GlobalTheory_ThFr_IsAdapted_splitMat_mulVec_part
-- name    : GlobalTheory.ThFr.IsAdapted.splitMat_mulVec_part
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:35:58.267125+00:00
-- url     : https://prove2.me/theorems/6a2c2291-554f-5239-a9bc-fcde0d25bd36
-- title:
--   Is Adapted: split Mat mul Vec part
-- statement:
--   The Is Adapted construction uses the split Mat mul Vec part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L437-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L437-L458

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
variable {X} {ξ : Fin r → E}
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (hs : IsSympl X bas) {S : Finset (Fin g)}
  (hA : IsAdapted X bas ξ S) (idx : Fin g ≃ X.Ψ × Fin r)
include hs hA

theorem GlobalTheory.ThFr.IsAdapted.splitMat_mulVec_part (hξ : ξ ∈ X.Λ) {y : Frame X.Ψ r} (hy : y ∈ X.dom)
    (h : coper X y ξ = 0) (τ : X.Ψ) :
    splitMat X bas idx y *ᵥ (perGe X y ξ τ ∘ idx) = 0 ∧
      splitMat X bas idx y *ᵥ (perLt X y ξ τ ∘ idx) = 0 := by sorry
