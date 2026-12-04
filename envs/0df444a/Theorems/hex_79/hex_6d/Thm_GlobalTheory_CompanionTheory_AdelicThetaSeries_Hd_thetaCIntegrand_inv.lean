-- Prove2me | Theorems.hex_79.hex_6d.Thm_GlobalTheory_CompanionTheory_AdelicThetaSeries_Hd_thetaCIntegrand_inv
-- name    : GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd.thetaCIntegrand_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:18:08.97835+00:00
-- url     : https://prove2.me/theorems/796dea65-9ea0-5144-bc90-e7a50b1225a0
-- title:
--   Hd: theta CIntegrand inv
-- statement:
--   The Hd construction uses the theta CIntegrand inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ThetaCIntegrandMulDiagonalToNormOne.lean#L40-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ThetaCIntegrandMulDiagonalToNormOne.lean#L40-L61

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_40.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCIntegrandMulDiagonalToNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicThetaSeries GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd.thetaCIntegrand_inv (w : InfinitePlace k) {F : (ι → 𝔸[k]) → ℂ}
    (hF : F ∈ schwartzBruhatPi k ι) (ω : HeckeCharacter k) (t : {r : ℝ // 0 < r})
    (u : normOneSubgroup k) :
    thetaCIntegrand w F ω t⁻¹ u =
      ((t : ℝ) : ℂ) ^ Fintype.card ι * thetaCIntegrand w (adelicFourierPi k F) ω⁻¹ t u⁻¹ := by sorry
