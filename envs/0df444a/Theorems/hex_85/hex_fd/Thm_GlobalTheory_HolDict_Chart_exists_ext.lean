-- Prove2me | Theorems.hex_85.hex_fd.Thm_GlobalTheory_HolDict_Chart_exists_ext
-- name    : GlobalTheory.HolDict.Chart.exists_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:02:56.527171+00:00
-- url     : https://prove2.me/theorems/85fdc707-58e9-5e90-ac20-86e466517cb3
-- title:
--   Chart: exists ext
-- statement:
--   The Chart construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L61-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L61-L86

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext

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

theorem GlobalTheory.HolDict.Chart.exists_ext (T : Set (skew σ)) (hT : Submodule.span ℝ T = ⊤) (f : 𝔸 → ℂ)
    (hf : ∀ (k : ℕ) (Y : Fin k → skew σ), (∀ i, Y i ∈ T) → ∀ u, σ u * u = 1 →
      ContDiff ℝ ∞ fun t : Fin k → ℝ => f (u * (List.ofFn fun i => exp (t i • (Y i : 𝔸))).prod))
    {u : 𝔸} (hu : σ u * u = 1) :
    ∃ F : 𝔸 → ℂ, ContDiffAt ℝ ∞ F u ∧ ∀ᶠ a in 𝓝 u, σ a * a = 1 → f a = F a := by sorry
