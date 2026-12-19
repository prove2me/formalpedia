-- Prove2me | Theorems.hex_83.hex_b2.Thm_UpperTheory_ConvolutionTheory_R_Cc2_norm_le
-- name    : UpperTheory.ConvolutionTheory.R.Cc2.norm_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T19:32:11.737886+00:00
-- url     : https://prove2.me/theorems/83b2d13f-bd17-5994-9c7f-bfacc35c44bb
-- title:
--   Cc2: norm le
-- statement:
--   The Cc2 construction uses the norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/ClassChar2.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/ClassChar2.lean#L16-L31

import Definitions.hex_74.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_SumSatUnit
import Definitions.hex_42.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_Decomp
import Definitions.hex_7e.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_PartBOfDecomposition
import Definitions.hex_38.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_SymmetricAdjointFrobenius_QuadOf
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlobalArtinReciprocityHolds
import Definitions.hex_6d.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_ClassChar2
import Theorems.hex_98.hex_57.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_norm_le
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_b2.hex_bb.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_norm_le
import Theorems.hex_c6.hex_dc.Thm_GlobalTheory_DatAtCheck_norm_le
import Theorems.hex_a0.hex_57.Thm_GlobalTheory_Doubling_IsIwasawa_norm_le
import Theorems.hex_da.hex_bb.Thm_GlobalTheory_LFun_Bounded_norm_le
import Theorems.hex_53.hex_1b.Thm_GlobalTheory_MatchParts_norm_le
import Theorems.hex_44.hex_02.Thm_GlobalTheory_NormSum_Denom_InCodiff_norm_le
import Theorems.hex_61.hex_45.Thm_GlobalTheory_UnitTheta_norm_le
import Theorems.hex_f6.hex_2d.Thm_PositivityTheory_AdelicQuotientData_LogNormEstimates_norm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R
open UpperTheory.ConvolutionTheory.R.Cc2

theorem UpperTheory.ConvolutionTheory.R.Cc2.norm_le {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {q : ℕ} (hq : 1 < q)
    (h : ∀ x : 𝓞 K, x - x ^ q ∈ w.asIdeal) : normV w ≤ q := by sorry
