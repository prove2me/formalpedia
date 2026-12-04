-- Prove2me | Theorems.hex_4c.hex_f3.Thm_PositivityTheory_Rg_Rs_JSqIntGlue_continuous_aR
-- name    : PositivityTheory.Rg.Rs.JSqIntGlue.continuous_aR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:51:12.051796+00:00
-- url     : https://prove2.me/theorems/4cf3a3c8-6432-5a52-bdde-fb75234275e6
-- title:
--   JSq Int Glue: continuous a R
-- statement:
--   The JSq Int Glue construction uses the continuous a R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/SquareIntegrableCovers/SetLIntegralLeOfCover.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/SquareIntegrableCovers/SetLIntegralLeOfCover.lean#L49-L54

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

theorem PositivityTheory.Rg.Rs.JSqIntGlue.continuous_aR (r : ℕ) : Continuous fun t : ℝ => An.aR K n r t := by sorry
