-- Prove2me | Theorems.hex_da.hex_09.Thm_GlobalTheory_WeakHolFamily_locally_uniform_moderate_growth
-- name    : GlobalTheory.WeakHolFamily.locally_uniform_moderate_growth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:28.938029+00:00
-- url     : https://prove2.me/theorems/da0935b9-51a2-5301-8a45-f2770798f8b9
-- title:
--   Weak Hol Family: locally uniform moderate growth
-- statement:
--   The Weak Hol Family construction uses the locally uniform moderate growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyUniformModerateGrowth.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyUniformModerateGrowth.lean#L13-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_22.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyUniformModerateGrowth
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
open GlobalTheory GlobalTheory.WeakHolFamily

theorem GlobalTheory.WeakHolFamily.locally_uniform_moderate_growth :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (H : ℂ → GAd σ J → ℂ) (s₀ : ℂ) (U : Set ℂ), U ∈ 𝓝 s₀ →
    (∀ s ∈ U, IsSmoothModerate σ J (H s)) →
    (∀ μ, GlobalTheory.EisLine.IsModerateForm σ J μ → DifferentiableOn ℂ (fun s => μ (H s)) U) →
    ∃ V ∈ 𝓝 s₀, ∃ (C : ℝ) (N : ℕ), ∀ s ∈ V, ∀ g, ‖H s g‖ ≤ C * (height σ J g : ℝ) ^ N := by sorry
