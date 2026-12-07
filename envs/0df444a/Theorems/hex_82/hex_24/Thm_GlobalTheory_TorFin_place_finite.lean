-- Prove2me | Theorems.hex_82.hex_24.Thm_GlobalTheory_TorFin_place_finite
-- name    : GlobalTheory.TorFin.place_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:10:02.135877+00:00
-- url     : https://prove2.me/theorems/82248ca7-54d5-50f2-8e44-4b50fa954372
-- title:
--   Tor Fin: place finite
-- statement:
--   The Tor Fin construction uses the place finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFunctionTwistBounded.lean#L268-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFunctionTwistBounded.lean#L268-L304

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesInf
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_70.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdapted
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueStatement
import Definitions.hex_c8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneIntegralSkewHermitianTwist
import Definitions.hex_ff.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolicStatement
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLocalLieRepresentationStatement
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLieStatement
import Definitions.hex_b5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleFiniteQuotientStatement
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariantStatement
import Definitions.hex_3a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneRightStatement
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneLeftStatement
import Definitions.hex_f8.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWordsStatement
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExponentialProjectionStatement
import Definitions.hex_8d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationInvariantStatement
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMemStatement
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainIntegralStatement
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimProductTranslatesStatement
import Definitions.hex_d7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNormAdaptedPosStatement
import Definitions.hex_f0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementInfinitePointsStatement
import Definitions.hex_87.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionTwistBounded
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorFin
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open GlobalTheory.Orb (archMat)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.TorFin.place_finite (h : IsCMExt F E σ) (hJ : IsHermND σ J) (x : Fin n → E) {w : InfinitePlace F} (τ : EmbOver E w)
    {y : Fin n → ℂ} (hxx : (star (fun i => τ.1 (x i)) ᵥ* J.map τ.1) ⬝ᵥ (fun i => τ.1 (x i)) = 0)
    (hyy : (star y ᵥ* J.map τ.1) ⬝ᵥ y = 0) (hxy : (star (fun i => τ.1 (x i)) ᵥ* J.map τ.1) ⬝ᵥ y = 1)
    {c : GAd σ J → ℂ} (hc : IsSm σ J c)
    (hcN : ∀ ν ∈ unipRad σ J (Matrix.of fun i (_ : Fin 1) => x i), ∀ g, c (ν * g) = c g)
    (hz : FiniteDimensional ℂ (Submodule.span ℂ {f | ∃ z, IsCentral σ J z ∧ f = dop z c})) :
    FiniteDimensional ℂ (Submodule.span ℂ {f : GAd σ J → ℂ | ∃ a ∈ {a | ∃ (b : GArch σ J w) (z : ℂ), z ≠ 0 ∧
      archMat σ J τ b = torMat (J.map τ.1) (fun i => τ.1 (x i)) y z ∧ a = embArch σ J w b}, f = fun g => c (a * g)}) := by sorry
