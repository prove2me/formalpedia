-- Prove2me | Theorems.hex_74.hex_eb.Thm_GlobalTheory_ThFr_IsAdapted_hMat_mulVec_part
-- name    : GlobalTheory.ThFr.IsAdapted.hMat_mulVec_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:31:39.504142+00:00
-- url     : https://prove2.me/theorems/74eb29fa-31e7-5d10-aea0-2581fccadf58
-- title:
--   Is Adapted: h Mat mul Vec part
-- statement:
--   The Is Adapted construction uses the h Mat mul Vec part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L300-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L300-L325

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
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (ξ : Fin r → E)
variable {X bas ξ}
variable (hs : IsSympl X bas)
include hs
variable {S : Finset (Fin g)} (hA : IsAdapted X bas ξ S)
include hA
variable (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.ThFr.IsAdapted.hMat_mulVec_part (hξ : ξ ∈ X.Λ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ)
    (j : Fin g) :
    (hMat X bas idx x *ᵥ (perGe X x ξ τ ∘ idx)) j = -(I / 2 * X.c τ * conj (cuspLin X bas ξ τ j)) ∧
    (hMat X bas idx x *ᵥ (perLt X x ξ τ ∘ idx)) j = I / 2 * X.c τ * cuspLin X bas ξ τ j := by sorry
