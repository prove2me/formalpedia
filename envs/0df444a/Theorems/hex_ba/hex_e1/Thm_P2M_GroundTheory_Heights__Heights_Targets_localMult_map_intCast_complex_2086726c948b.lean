-- Prove2me | Theorems.hex_ba.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_Targets_localMult_map_intCast_complex_2086726c948b
-- name    : P2M_GroundTheory_Heights__Heights_Targets_localMult_map_intCast_complex_2086726c948b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:13:20.065403+00:00
-- url     : https://prove2.me/theorems/bae11f5e-d7c1-59b0-8557-3e7f7e532e94
-- title:
--   P2 M Ground Theory Heights  Heights Targets local Mult map int Cast complex 2086726c948b: P2 M Ground Theory Heights  Heights Targets local Mult map int Cast complex 2086726c948b
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets local Mult map int Cast complex 2086726c948b construction uses the P2 M Ground Theory Heights  Heights Targets local Mult map int Cast complex 2086726c948b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSectionLength.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSectionLength.lean#L20-L32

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

theorem P2M_GroundTheory_Heights__Heights_Targets_localMult_map_intCast_complex_2086726c948b {τ : Type} [Fintype τ] (J W : Ideal (MvPolynomial τ ℤ)) [W.IsPrime]
    (W'' : Ideal (MvPolynomial τ ℂ)) (hW'' : W'' ∈ (W.map (MvPolynomial.map (Int.castRingHom ℂ))).minimalPrimes) :
    localMult (J.map (MvPolynomial.map (Int.castRingHom ℂ))) W'' = localMult J W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«localMult_map_intCast_complex» := P2M_GroundTheory_Heights__Heights_Targets_localMult_map_intCast_complex_2086726c948b
