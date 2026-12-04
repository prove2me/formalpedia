-- Prove2me | Theorems.hex_5b.hex_d5.Thm_PositivityTheory_Rg_Rs_JSqIntGlue_exists_mem_slab
-- name    : PositivityTheory.Rg.Rs.JSqIntGlue.exists_mem_slab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:51:28.659033+00:00
-- url     : https://prove2.me/theorems/5bd55b1b-53b9-5895-b9cd-676e4d0d5b4a
-- title:
--   JSq Int Glue: exists mem slab
-- statement:
--   The JSq Int Glue construction uses the exists mem slab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/SquareIntegrableCovers/SetLIntegralLeOfCover.lean#L114-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/SquareIntegrableCovers/SetLIntegralLeOfCover.lean#L114-L159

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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem PositivityTheory.Rg.Rs.JSqIntGlue.exists_mem_slab (hS : ∀ t, splitCentre E N t = An.tor E fun _ => t) (hL : latticeGL E N = An.lat E N)
    {ω : Set (GA E N)} {t : ℝ} (ht : 0 < t)
    (hsieg : ∀ g : GroundTheory.Automorphic.AdelicGLn.AdelicGL E N, ∃ γ : GL (Fin N) E,
      GroundTheory.Automorphic.AdelicGLn.diagonal E N γ * g ∈ GroundTheory.Automorphic.Reduction.siegelSet N ω t)
    (g : GA E N) : ∃ γ ∈ latticeGL E N, γ * g ∈ An.slab ω (max 0 (-Real.log t)) := by sorry
