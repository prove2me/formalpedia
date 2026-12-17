-- Prove2me | Theorems.hex_a7.hex_db.Thm_GlobalTheory_SelfInterImage_formHeight_linSubst_eq
-- name    : GlobalTheory.SelfInterImage.formHeight_linSubst_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:20:52.339563+00:00
-- url     : https://prove2.me/theorems/a7dbaac3-663a-546b-9067-b729f46d1550
-- title:
--   Self Inter Image: form Height lin Subst eq
-- statement:
--   The Self Inter Image construction uses the form Height lin Subst eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsHeightLowerBound.lean#L88-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsHeightLowerBound.lean#L88-L107

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FsSumPos
import Definitions.hex_96.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterShiftLeOfBase
import Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
import Definitions.hex_17.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousRenameCastLE
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimOneOfFiniteGeneric
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_39.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjugateEmbeddingEqConjMulUnitary
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_78.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInverseCoordinateNormalFormStatement
import Definitions.hex_2d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryConjugateMatrixFamilyStatement
import Definitions.hex_37.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormCoordinateSubstitutionStatement
import Definitions.hex_2c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartGenericPointFunctionStatement
import Definitions.hex_6f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartSurjectiveFunctionStatement
import Definitions.hex_e2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMetricUnitaryGaugeStatement
import Definitions.hex_6e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsHeightLowerBound
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.ChowHt GlobalTheory.CompHt
open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.SelfInterImage

theorem GlobalTheory.SelfInterImage.formHeight_linSubst_eq {K : Type} [Field K] [NumberField K] {B N n δ : ℕ} (hN : 0 < N) (hNn : N ≤ n)
    {g : Matrix (Fin N) (Fin n) K} {A : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    {A' : (K →+* ℂ) → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ σ, (A σ).det ≠ 0)
    (h : ∀ σ : K →+* ℂ, g.map σ * A' σ =
      A σ * Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : ℂ) else 0)
    {f : MvPolynomial (Fin B × Fin N) K} (hf : f ≠ 0) (hm : ReciprocityTheory.MultiplicativeHeights.IsMultiHomogeneous (fun _ => δ) f) :
    formHeight δ (1 : Matrix (Fin n) (Fin n) K) A' (linSubst g f) = formHeight δ g A f := by sorry
