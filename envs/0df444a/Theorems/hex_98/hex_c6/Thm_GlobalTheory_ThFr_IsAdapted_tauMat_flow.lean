-- Prove2me | Theorems.hex_98.hex_c6.Thm_GlobalTheory_ThFr_IsAdapted_tauMat_flow
-- name    : GlobalTheory.ThFr.IsAdapted.tauMat_flow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:31:21.373448+00:00
-- url     : https://prove2.me/theorems/98c6366b-c927-5928-9a26-8dd6e9695b06
-- title:
--   Is Adapted: tau Mat flow
-- statement:
--   The Is Adapted construction uses the tau Mat flow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L327-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L327-L342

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

theorem GlobalTheory.ThFr.IsAdapted.tauMat_flow (hξ : X.IsIso ξ) (s : X.Ψ → ℂ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    tauMat X bas idx (X.flow ξ s x) =
      tauMat X bas idx x + ∑ τ, s τ • (cuspMat X bas ξ τ).map fun t : ℝ => (t : ℂ) := by sorry
