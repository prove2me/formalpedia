-- Prove2me | Theorems.hex_86.hex_de.Thm_UpperTheory_V_Cu2_AlgType_good_one
-- name    : UpperTheory.V.Cu2.AlgType.good_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:45:12.525954+00:00
-- url     : https://prove2.me/theorems/86de986f-e7a1-56db-ad29-1c1636e7c979
-- title:
--   Alg Type: good one
-- statement:
--   The Alg Type construction uses the good one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PAlgType.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PAlgType.lean#L42-L45

import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Definitions.hex_96.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PAlgType
import Theorems.hex_37.hex_c0.Thm_Formalism_BasicNotions_Loc_GoodCoef_good_one
import Theorems.hex_fa.hex_e6.Thm_Formalism_FG_InjVAux_good_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_41.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_good_one
import Theorems.hex_4d.hex_8d.Thm_Formalism_L2_SG_NormCut_good_one
import Theorems.hex_f7.hex_2d.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_IsGood_good_one
import Theorems.hex_0f.hex_9e.Thm_GlobalTheory_Mem_Top_TupTie_good_one
import Theorems.hex_b1.hex_00.Thm_PI_Mk_good_one
import Theorems.hex_41.hex_74.Thm_PI_NglqJacSplitW_good_one
import Theorems.hex_04.hex_5d.Thm_PI_UnitaryDimensionFormula_NormCutK_good_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu2
open UpperTheory.V.Cu2.AlgType
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.Cu2.AlgType.good_one {art : Ideles K →* Gab K Ω} {ι : Qbar l ≃+* ℂ} {t : (K →+* ℂ) → ℤ}
    {ψ : G K Ω →* (Qbar l)ˣ} (h : Good art ι t ψ) : Good art ι 0 1 := by sorry
