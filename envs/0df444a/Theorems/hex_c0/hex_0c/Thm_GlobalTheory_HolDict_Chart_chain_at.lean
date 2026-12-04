-- Prove2me | Theorems.hex_c0.hex_0c.Thm_GlobalTheory_HolDict_Chart_chain_at
-- name    : GlobalTheory.HolDict.Chart.chain_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:01.171364+00:00
-- url     : https://prove2.me/theorems/c00c62ce-2ade-53be-ab62-61791f082562
-- title:
--   Chart: chain at
-- statement:
--   The Chart construction uses the chain at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L244-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L244-L272

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HolDict GlobalTheory.SmoothForms NormedSpace
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Chart
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Hm : ι → Mt n} (hH : ∀ τ, (Hm τ).IsHermitian ∧ (Hm τ).det ≠ 0)
include hH

theorem GlobalTheory.HolDict.Chart.chain_at {f : (ι → Mt n) → ℂ} (hf : SmFn Hm f) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : E → ι → Fin n → Fin n → ℂ} {x : E} (hγ : ContDiffAt ℝ ∞ γ x)
    (hu : ∀ᶠ y in 𝓝 x, (fun τ => Matrix.of (γ y τ)) ∈ UG Hm) :
    ContDiffAt ℝ ∞ (fun y => f fun τ => Matrix.of (γ y τ)) x ∧ ∀ v : E,
      fderiv ℝ (fun y => f fun τ => Matrix.of (γ y τ)) x v =
        ∑ τ, der τ ((Matrix.of (γ x τ))⁻¹ * Matrix.of (fderiv ℝ γ x v τ)) f (fun τ => Matrix.of (γ x τ)) := by sorry
