-- Prove2me | Theorems.hex_78.hex_eb.Thm_GlobalTheory_CompanionTheory_EpsteinRankN_Hd_thetaC_scalC_eq
-- name    : GlobalTheory.CompanionTheory.EpsteinRankN.Hd.thetaC_scalC_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:29:30.470548+00:00
-- url     : https://prove2.me/theorems/78eb838a-8574-5101-9aa2-37ff2411271a
-- title:
--   Hd: theta C scal C eq
-- statement:
--   The Hd construction uses the theta C scal C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ThetaCScalCEq.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ThetaCScalCEq.lean#L26-L42

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_b4.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_MeasurePreservingCompEquiv
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinRankN GlobalTheory.CompanionTheory.EpsteinRankN.Hd
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EpsteinRankN.Hd.thetaC_scalC_eq {F : (ι → 𝔸[k]) → ℂ} (hF : F ∈ schwartzBruhatPi k ι) (a : IdeleGroup k) :
    thetaC F (scalC a) =
      ((((ideleModule k a : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) *
        thetaC (adelicFourierPi k F) (scalC a⁻¹) := by sorry
