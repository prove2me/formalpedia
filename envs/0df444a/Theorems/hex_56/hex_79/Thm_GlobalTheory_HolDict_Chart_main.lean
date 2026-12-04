-- Prove2me | Theorems.hex_56.hex_79.Thm_GlobalTheory_HolDict_Chart_main
-- name    : GlobalTheory.HolDict.Chart.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:45:29.721952+00:00
-- url     : https://prove2.me/theorems/56790b73-7a68-52b4-8c58-e7901c2a7d7c
-- title:
--   Chart: main
-- statement:
--   The Chart construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L276-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L276-L287

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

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

theorem GlobalTheory.HolDict.Chart.main : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Hm : ι → Mt n),
    (∀ τ, (Hm τ).IsHermitian ∧ (Hm τ).det ≠ 0) → ∀ f, SmFn Hm f →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (U : Set E)
      (γ : E → ι → Fin n → Fin n → ℂ), IsOpen U → ContDiffOn ℝ ∞ γ U →
      (∀ x ∈ U, (fun τ => Matrix.of (γ x τ)) ∈ UG Hm) →
      ContDiffOn ℝ ∞ (fun x => f fun τ => Matrix.of (γ x τ)) U ∧ ∀ x ∈ U, ∀ v : E,
        fderiv ℝ (fun y => f fun τ => Matrix.of (γ y τ)) x v =
          ∑ τ, der τ ((Matrix.of (γ x τ))⁻¹ * Matrix.of (fderiv ℝ γ x v τ)) f (fun τ => Matrix.of (γ x τ)) := by sorry
