-- Prove2me | Theorems.hex_8c.hex_4a.Thm_GlobalTheory_HolDict_Chart_chain
-- name    : GlobalTheory.HolDict.Chart.chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:45:29.099722+00:00
-- url     : https://prove2.me/theorems/8c4a00ca-1600-57e5-95a6-4570e226126e
-- title:
--   Chart: chain
-- statement:
--   The Chart construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L89-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L89-L130

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain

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
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] (σ : 𝔸 →ₗ[ℝ] 𝔸)
variable {σ} (anti : ∀ a b, σ (a * b) = σ b * σ a) (one : σ 1 = 1) (invol : ∀ a, σ (σ a) = a)
include anti one invol

theorem GlobalTheory.HolDict.Chart.chain (T : Set (skew σ)) (hT : Submodule.span ℝ T = ⊤) (f : 𝔸 → ℂ)
    (hf : ∀ (k : ℕ) (Y : Fin k → skew σ), (∀ i, Y i ∈ T) → ∀ u, σ u * u = 1 →
      ContDiff ℝ ∞ fun t : Fin k → ℝ => f (u * (List.ofFn fun i => exp (t i • (Y i : 𝔸))).prod))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : E → 𝔸} {x : E} (hγ : ContDiffAt ℝ ∞ γ x)
    (hu : ∀ᶠ y in 𝓝 x, σ (γ y) * γ y = 1) :
    ContDiffAt ℝ ∞ (fun y => f (γ y)) x ∧ ∃ D : 𝔸 →L[ℝ] ℂ,
      (∀ X, σ X = -X → deriv (fun t : ℝ => f (γ x * exp (t • X))) 0 = D X) ∧
      ∀ v, σ (σ (γ x) * fderiv ℝ γ x v) = -(σ (γ x) * fderiv ℝ γ x v) ∧
        fderiv ℝ (fun y => f (γ y)) x v = D (σ (γ x) * fderiv ℝ γ x v) := by sorry
