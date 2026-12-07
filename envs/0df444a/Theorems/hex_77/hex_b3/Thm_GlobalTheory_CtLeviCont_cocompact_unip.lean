-- Prove2me | Theorems.hex_77.hex_b3.Thm_GlobalTheory_CtLeviCont_cocompact_unip
-- name    : GlobalTheory.CtLeviCont.cocompact_unip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:45:50.998484+00:00
-- url     : https://prove2.me/theorems/77b363f0-8bb7-5f82-ae1f-0320db877154
-- title:
--   Ct Levi Cont: cocompact unip
-- statement:
--   The Ct Levi Cont construction uses the cocompact unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneIntegralSkewHermitianTwist.lean#L113-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneIntegralSkewHermitianTwist.lean#L113-L135

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_70.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdapted
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueStatement
import Definitions.hex_5a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffUnipotentRadicalStatement
import Definitions.hex_c8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneIntegralSkewHermitianTwist
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
noncomputable section
open GlobalTheory GlobalTheory.CtLeviCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CtLeviCont.cocompact_unip (σ : E →ₐ[F] E) (B : Base F E) (hcm : IsCMExt F E σ) {d r s : ℕ} (W : Spc F E d)
    (hW : W.IsSkew σ B r s) (hσ : ∀ x, σ (σ x) = x) (c : E) (hc : c ≠ 0) (hcs : σ c = -c) {d₁ : ℕ} (W₁ : Spc F E d₁)
    (H' : Plane E d d₁) {i₀ i₁ : ℕ} (hH : H'.IsAdapted σ B W W₁ i₀ i₁) :
    GlobalTheory.Cusp.Cocompact (ratU σ W.J) (unip σ W H') := by sorry
