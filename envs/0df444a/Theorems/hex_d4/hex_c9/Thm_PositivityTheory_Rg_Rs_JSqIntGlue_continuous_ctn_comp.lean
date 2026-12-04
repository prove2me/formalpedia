-- Prove2me | Theorems.hex_d4.hex_c9.Thm_PositivityTheory_Rg_Rs_JSqIntGlue_continuous_ctn_comp
-- name    : PositivityTheory.Rg.Rs.JSqIntGlue.continuous_ctn_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:51:27.540562+00:00
-- url     : https://prove2.me/theorems/d4c9e321-beea-52dc-ad73-892f65dd878e
-- title:
--   JSq Int Glue: continuous ctn comp
-- statement:
--   The JSq Int Glue construction uses the continuous ctn comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/SquareIntegrableCovers/SetLIntegralLeOfCover.lean#L56-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/SquareIntegrableCovers/SetLIntegralLeOfCover.lean#L56-L74

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary
open scoped Pointwise ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JSqIntGlue
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.JSqIntGlue.continuous_ctn_comp {φ : GroundTheory.Automorphic.AdelicGLn.AdelicGL K n → ℂ} (hφ : Continuous φ) (r : ℕ)
    {h : ℝ → GroundTheory.Automorphic.AdelicGLn.AdelicGL K n} (hh : Continuous h) :
    Continuous fun t => An.ctn r φ (h t) := by sorry
