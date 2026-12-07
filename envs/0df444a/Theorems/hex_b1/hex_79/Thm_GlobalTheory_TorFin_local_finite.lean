-- Prove2me | Theorems.hex_b1.hex_79.Thm_GlobalTheory_TorFin_local_finite
-- name    : GlobalTheory.TorFin.local_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:09:59.604907+00:00
-- url     : https://prove2.me/theorems/b179e7d2-7d3f-5baf-b469-b5dd6079faf8
-- title:
--   Tor Fin: local finite
-- statement:
--   The Tor Fin construction uses the local finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFunctionTwistBounded.lean#L120-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFunctionTwistBounded.lean#L120-L232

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
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open Matrix
open scoped ContDiff

theorem GlobalTheory.TorFin.local_finite {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
    (hJ : Jᴴ = J) (hd : IsUnit J.det) (hs : IsMulOn J s) {x y : Fin n → ℂ} (hxx : (star x ᵥ* J) ⬝ᵥ x = 0)
    (hyy : (star y ᵥ* J) ⬝ᵥ y = 0) (hxy : (star x ᵥ* J) ⬝ᵥ y = 1) (N : Subgroup G)
    (hN : ∀ u, IsUni J u → u - 1 ∈ nilRad J x → s u ∈ N)
    (hG : ∀ a : G, ∃ u b, IsUni J u ∧ (∀ v, IsUni J v → b * s v = s v * b) ∧ a = s u * b)
    {c : G → ℂ} (hc : c ∈ smLoc J s) (hcN : ∀ ν ∈ N, ∀ g, c (ν * g) = c g)
    (hz : FiniteDimensional ℂ (Submodule.span ℂ {f | ∃ z : List (ℝ → G) →₀ ℂ,
      (∀ l ∈ z.support, ∀ γ ∈ l, ∃ Z, IsSkew J Z ∧ γ = lineOf s Z) ∧
      (∀ f ∈ smLoc J s, ∀ a g, wop z (fun x => f (x * a)) g = wop z f (g * a)) ∧ f = wop z c})) :
    FiniteDimensional ℂ (Submodule.span ℂ {f : G → ℂ | ∃ z : ℂ, z ≠ 0 ∧ f = fun g => c (s (torMat J x y z) * g)}) := by sorry
