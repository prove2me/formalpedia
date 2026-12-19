-- Prove2me | Theorems.hex_8c.hex_bb.Thm_UpperTheory_Gal_InertialTypesAlt_tensFix
-- name    : UpperTheory.Gal.InertialTypesAlt.tensFix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T03:12:53.362495+00:00
-- url     : https://prove2.me/theorems/8cbbf928-9f1e-5fa4-a3be-d2baefd46792
-- title:
--   Inertial Types Alt: tens Fix
-- statement:
--   The Inertial Types Alt construction uses the tens Fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PTensFix.lean#L134-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PTensFix.lean#L134-L165

import Definitions.hex_07.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_ResEmbCompat
import Definitions.hex_2b.hex_91.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Stabilizer
import Definitions.hex_90.hex_d2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SmoothOf
import Definitions.hex_f6.hex_ef.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SmoothTensorFactor
import Definitions.hex_da.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PTensFix
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7e.hex_d3.Thm_GlobalTheory_IwahoriInj_mem_fixed
import Theorems.hex_d1.hex_22.Thm_GlobalTheory_LBC_IsTwInt_mem_fixed
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e1.hex_a0.Thm_GlobalTheory_OpTrace_mem_fixed
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Shin
open GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.V.Published UpperTheory.CBC UpperTheory.Gal.InertialTypesAlt
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.Parabolic (mem_fixed)
open UpperTheory.Gal.InertialTypesAlt.TensorFixedVectors

theorem UpperTheory.Gal.InertialTypesAlt.tensFix :
    TensFix := by sorry
