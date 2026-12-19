-- Prove2me | Theorems.hex_61.hex_28.Thm_GlobalTheory_HilbertThetaSeries_QAff_denom_aff
-- name    : GlobalTheory.HilbertThetaSeries.QAff.denom_aff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:57:11.766424+00:00
-- url     : https://prove2.me/theorems/6128969d-bf93-5b94-9a3e-8e12fabb27ab
-- title:
--   QAff: denom aff
-- statement:
--   The QAff construction uses the denom aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HasQExpansionAffineTranslateCoeff.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HasQExpansionAffineTranslateCoeff.lean#L50-L52

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashRationalMatrixProperties
import Definitions.hex_ad.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HasQExpansionAffineTranslateCoeff
import Theorems.hex_8e.hex_1a.Thm_Formalism_BranchingDeterminantCap_GoodDualLattice_denom
import Theorems.hex_66.hex_95.Thm_Formalism_DivisionValues_GluingInclusion_denom
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_0b.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_denom
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_NormSum_RepAt_denom
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_26.hex_95.Thm_PIW_AdelClassFin_DictGen_denom
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.QAff
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem GlobalTheory.HilbertThetaSeries.QAff.denom_aff (ε : Fˣ) (b : F) (v : InfinitePlace F) (w : ℂ) :
    UpperHalfPlane.denom (cmp v (toInf (aff ε b))) w = 1 := by sorry
