-- Prove2me | Theorems.hex_81.hex_41.Thm_GlobalTheory_ThFr_mulVec_per_smul
-- name    : GlobalTheory.ThFr.mulVec_per_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:31:40.942852+00:00
-- url     : https://prove2.me/theorems/81419d29-ccc7-599e-8191-5d1808314887
-- title:
--   Th Fr: mul Vec per smul
-- statement:
--   The Th Fr construction uses the mul Vec per smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L101-L108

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

theorem GlobalTheory.ThFr.mulVec_per_smul (idx : Fin g ≃ X.Ψ × Fin r) (M : Matrix (Fin g) (Fin g) ℂ)
    (x : Frame X.Ψ r) (s : X.Ψ → ℂ) (α : E) (v : Fin r → E) (j : Fin g) :
    (M *ᵥ fun i => s (idx i).1 * per X x (α • v) (idx i)) j = ∑ τ, s τ *
      (τ.1 α * (M *ᵥ (perGe X x v τ ∘ idx)) j + conj (τ.1 α) * (M *ᵥ (perLt X x v τ ∘ idx)) j) := by sorry
