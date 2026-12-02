-- Prove2me | Theorems.hex_ae.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartSectionLength_proof_b1bd7ceec485
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ChartSectionLength_proof_b1bd7ceec485
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:15:00.798844+00:00
-- url     : https://prove2.me/theorems/ae88f1e6-4ac8-5973-80f7-df1f2e740942
-- title:
--   P2 M Ground Theory Heights  Heights Targets Chart Section Length proof b1bd7ceec485: P2 M Ground Theory Heights  Heights Targets Chart Section Length proof b1bd7ceec485
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Chart Section Length proof b1bd7ceec485 construction uses the P2 M Ground Theory Heights  Heights Targets Chart Section Length proof b1bd7ceec485 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSectionLength.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSectionLength.lean#L39-L46

import Mathlib
import Definitions.hex_b7.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSectionLength
import Definitions.hex_fa.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartConeLength
import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_6f.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexMinimalPrimesContract
import Definitions.hex_82.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPrimeComplexRadical
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_4a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSectionLength
import Theorems.hex_ab.hex_82.Thm_P2M_GroundTheory_Heights__Heights_FundCycleBaseChange_proof_63fe28d8b32b
import Theorems.hex_c5.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexMinimalPrimesContract_proof_3ede0676b13c
import Theorems.hex_f8.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PrimeComplexRadical_proof_585253e2adbe
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_7e.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_localMult_map_of_flat_9840763cb348
import Theorems.hex_c8.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_map_eq_maximalIdeal_of_isRadical_fa5b08ef435e
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing multAt divSuppArith)
open GroundTheory.Heights₂.Heights (localMult localMult_map_of_flat map_eq_maximalIdeal_of_isRadical)
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem P2M_GroundTheory_Heights__Heights_Targets_ChartSectionLength_proof_b1bd7ceec485 (hComp : ChartConeComponent.Statement) (hLen : ChartConeLength.Statement) :
    ChartSectionLength.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ChartSectionLength».«proof» := P2M_GroundTheory_Heights__Heights_Targets_ChartSectionLength_proof_b1bd7ceec485
