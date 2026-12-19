-- Prove2me | Theorems.hex_8d.hex_c3.Thm_UpperTheory_V_Af_Tw_descend
-- name    : UpperTheory.V.Af.Tw.descend
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T13:42:33.030815+00:00
-- url     : https://prove2.me/theorems/8dc3d155-9601-57e7-90cb-257d34f95946
-- title:
--   Tw: descend
-- statement:
--   The Tw construction uses the descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TwistedAutomorphicForms/Descend.lean#L5-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TwistedAutomorphicForms/Descend.lean#L5-L46

import Definitions.hex_f5.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_EqOneOfMemLev
import Definitions.hex_21.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_Descend
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2e.hex_a0.Thm_Formalism_InvariantFactorPaths_G7_DeterminantJetScaling_descend
import Theorems.hex_21.hex_e2.Thm_Formalism_InvariantFactorPaths_G7_EGaussK_descend
import Theorems.hex_c4.hex_69.Thm_Formalism_L2_SG_Pf_Level_descend
import Theorems.hex_d3.hex_00.Thm_GlobalTheory_EquivDesc_descend
import Theorems.hex_4d.hex_09.Thm_GlobalTheory_Ex_TorsDesc_descend
import Theorems.hex_84.hex_df.Thm_GlobalTheory_KeyKa_KoszulEx_Ex_descend
import Theorems.hex_5b.hex_bd.Thm_GlobalTheory_KosResidueExact_descend
import Theorems.hex_08.hex_52.Thm_GlobalTheory_PureType_IsHomFamily_descend
import Theorems.hex_b1.hex_2d.Thm_GlobalTheory_SigmaConj_EndSer_descend
import Theorems.hex_9e.hex_aa.Thm_GlobalTheory_ZH_TwSec_Cob_descend
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal

theorem UpperTheory.V.Af.Tw.descend :
    UpperTheory.V.Af.Tw.Descend := by sorry
