-- Prove2me | Theorems.hex_d5.hex_27.Thm_GlobalTheory_CircleDop_lineDer_circleIntegral
-- name    : GlobalTheory.CircleDop.lineDer_circleIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:33.993881+00:00
-- url     : https://prove2.me/theorems/d527cf8e-b794-51eb-8e8a-b789fccc1740
-- title:
--   Circle Dop: line Der circle Integral
-- statement:
--   The Circle Dop construction uses the line Der circle Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateEisensteinHolomorphicDerivative.lean#L60-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateEisensteinHolomorphicDerivative.lean#L60-L121

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicDerivative
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CircleDop
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.CircleDop.lineDer_circleIntegral (h : IsCMExt F E σ) {K : ℂ → GAd σ J → ℂ} {c : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn c (Metric.sphere s₀ r))
    (hK : ∀ w ∈ Metric.sphere s₀ r, GlobalTheory.WeakHolFamily.SmoothLines σ J (K w))
    {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ)
    (hcont : ∀ g, ContinuousOn (fun w => K w g) (Metric.sphere s₀ r))
    (hcont' : ∀ g, ContinuousOn (fun w => lineDer γ (K w) g) (Metric.sphere s₀ r))
    (hbd : ∃ (N : ℕ) (C : ℝ), ∀ w ∈ Metric.sphere s₀ r, ∀ g, ‖lineDer γ (K w) g‖ ≤ C * (height σ J g : ℝ) ^ N)
    (g : GAd σ J) :
    lineDer γ (fun g => ∮ w in C(s₀, r), c w * K w g) g = ∮ w in C(s₀, r), c w * lineDer γ (K w) g := by sorry
