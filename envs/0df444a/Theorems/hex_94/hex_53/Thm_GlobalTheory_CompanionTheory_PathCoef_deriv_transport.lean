-- Prove2me | Theorems.hex_94.hex_53.Thm_GlobalTheory_CompanionTheory_PathCoef_deriv_transport
-- name    : GlobalTheory.CompanionTheory.PathCoef.deriv_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:57:01.603305+00:00
-- url     : https://prove2.me/theorems/9453dcc7-7bd9-5c06-821e-37a765cfd807
-- title:
--   Path Coef: deriv transport
-- statement:
--   The Path Coef construction uses the deriv transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentLeftRule.lean#L157-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentLeftRule.lean#L157-L169

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_b9.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_InvMulSelfOfMemIndefiniteUnitary
import Definitions.hex_41.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentLeftRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PathCoef
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base
variable {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem GlobalTheory.CompanionTheory.PathCoef.deriv_transport (hσ : IsURepOn (UJset ε) σ) {g X : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε)
    (hX : inG ε X) {u u' : H} (hd : HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) u) u' 0) :
    HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • (g * X * g⁻¹))) (σ g u)) (σ g u') 0 := by sorry
