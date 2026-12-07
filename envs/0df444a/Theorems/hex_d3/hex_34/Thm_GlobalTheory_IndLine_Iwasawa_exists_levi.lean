-- Prove2me | Theorems.hex_d3.hex_34.Thm_GlobalTheory_IndLine_Iwasawa_exists_levi
-- name    : GlobalTheory.IndLine.Iwasawa.exists_levi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:09:03.181663+00:00
-- url     : https://prove2.me/theorems/d3349398-693c-5e0f-b4d3-0073b6079bdb
-- title:
--   Iwasawa: exists levi
-- statement:
--   The Iwasawa construction uses the exists levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDecompositionUnipotent.lean#L197-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDecompositionUnipotent.lean#L197-L249

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_61.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLawsStatement
import Definitions.hex_8e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParamSubgroupGeneratorsExistStatement
import Definitions.hex_a7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalarStatement
import Definitions.hex_6e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapStarMul
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDecompositionUnipotent
import Theorems.hex_e9.hex_58.Thm_GlobalTheory_RealIwasawa_exists_levi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.Iwasawa
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealLift.OneParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ}
variable {ι' : Matrix (Fin d₁) (Fin d) E}

theorem GlobalTheory.IndLine.Iwasawa.exists_levi (hcm : IsCMExt F E σ) (hH : H.IsAdapted σ B W W₁ i₀ i₁) (h : Hyp (σ : E →+* E) W.J H.x H.y H.ι ι')
    {γ : Multiplicative ℝ →* UA σ W.J} (hγ : γ ∈ Lines σ W)
    (hp : ∀ t, mat (γ t) * prX (cA σ : AE F E →+* AE F E) (incM F W.J) (incV F H.x) (incV F H.y) =
      prX (cA σ : AE F E →+* AE F E) (incM F W.J) (incV F H.x) (incV F H.y) * mat (γ t))
    (hq : ∀ t, mat (γ t) * prY (cA σ : AE F E →+* AE F E) (incM F W.J) (incV F H.x) (incV F H.y) =
      prY (cA σ : AE F E →+* AE F E) (incM F W.J) (incV F H.x) (incV F H.y) * mat (γ t)) :
    ∃ (τ : Multiplicative ℝ →* (AE F E)ˣ) (γ₁ : Multiplicative ℝ →* UA σ W₁.J), γ₁ ∈ Lines σ W₁ ∧
      ∀ t, IsLevi H (τ t) (γ₁ t) (γ t) := by sorry
