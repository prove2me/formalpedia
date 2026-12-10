-- Prove2me | Theorems.hex_59.hex_5f.Thm_GlobalTheory_EisCT_constTerm
-- name    : GlobalTheory.EisCT.constTerm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:09:07.923492+00:00
-- url     : https://prove2.me/theorems/595ffa9c-4ea1-59e8-8ce8-3543dc2f4b04
-- title:
--   Eis CT: const Term
-- statement:
--   The Eis CT construction uses the const Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermSetting.lean#L25-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermSetting.lean#L25-L97

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_99.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransversalForIsotropicColumnStatement
import Definitions.hex_b4.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionExpansionStatement
import Definitions.hex_25.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermRationalUnipotentStatement
import Definitions.hex_61.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHaarIntegralConstantStatement
import Definitions.hex_2d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSettingHeightContinuousStatement
import Definitions.hex_eb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirichletSeriesIntegralHolomorphicStatement
import Definitions.hex_7d.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesFunctionalBoundStatement
import Definitions.hex_71.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineSumUnipotentInvariantStatement
import Definitions.hex_f5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermFormulaStatement
import Definitions.hex_15.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermSetting
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory.EisCT

theorem GlobalTheory.EisCT.constTerm : GlobalTheory.Published.EisensteinIsotropicLine → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ) (Eis : ℂ → GAd σ J → ℂ) (c : ℂ → ℂ),
    HidaSetting σ J X Y L a h → EisensteinHyp σ J (col0 X) (col0 Y) h Eis c → ∃ mid : ℂ → GAd σ J → ℂ, (∀ g, DifferentiableOn ℂ (mid · g) {s : ℂ | ((n : ℝ) - 1) / 2 - 1 < s.re}) ∧ (∀ (μ : Measure (unipRad σ J (col0 X))) (𝓕 : Set (unipRad σ J (col0 X))), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratPts σ J).subgroupOf (unipRad σ J (col0 X))) 𝓕 μ → μ 𝓕 = 1 →
      ∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re → ∀ g, ∫ u in 𝓕, Eis s (u.1 * g) ∂μ =
        (h g : ℂ) ^ (s + (((n : ℂ) - 1) / 2)) + mid s g + c s * (h g : ℂ) ^ (-s + (((n : ℂ) - 1) / 2))) := by sorry
