-- Prove2me | Theorems.hex_a8.hex_a9.Thm_PositivityTheory_Rg_Rs_JSqIntGlue_exists_lt_of_finset
-- name    : PositivityTheory.Rg.Rs.JSqIntGlue.exists_lt_of_finset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:40.755585+00:00
-- url     : https://prove2.me/theorems/a8a97db3-5148-5da1-a19f-dfc06db4dac9
-- title:
--   JSq Int Glue: exists lt of finset
-- statement:
--   The JSq Int Glue construction uses the exists lt of finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/SquareIntegrableCovers/SetLIntegralLeOfCover.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/SquareIntegrableCovers/SetLIntegralLeOfCover.lean#L91-L108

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

theorem PositivityTheory.Rg.Rs.JSqIntGlue.exists_lt_of_finset (s : Finset ℂ) (ρ : ℝ) (h : ∀ z ∈ s, ‖z‖ < Real.exp ρ) :
    ∃ κ < ρ, ∀ z ∈ s, ‖z‖ < Real.exp κ := by sorry
