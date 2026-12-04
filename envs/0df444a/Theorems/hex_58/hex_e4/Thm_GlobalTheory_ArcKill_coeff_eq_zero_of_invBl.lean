-- Prove2me | Theorems.hex_58.hex_e4.Thm_GlobalTheory_ArcKill_coeff_eq_zero_of_invBl
-- name    : GlobalTheory.ArcKill.coeff_eq_zero_of_invBl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:53:59.983153+00:00
-- url     : https://prove2.me/theorems/58e409b2-2892-5d51-a8bf-7b79b2bc16ac
-- title:
--   Arc Kill: coeff eq zero of inv Bl
-- statement:
--   The Arc Kill construction uses the coeff eq zero of inv Bl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmArcFunctionalVanishesLowFourierJacobi.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmArcFunctionalVanishesLowFourierJacobi.lean#L24-L48

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_7a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumSectionValueCoeffEqFourierJacobiStatement
import Definitions.hex_33.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TraceFormIndependence
import Definitions.hex_90.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcFunctionalVanishesLowFourierJacobi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcKill
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}

theorem GlobalTheory.ArcKill.coeff_eq_zero_of_invBl (S : Finset (ArcLt Dw →₀ ℕ)) (f : (ArcLt Dw →₀ ℕ) → ℂ)
    (h : ∀ x : ArcLt Dw → ℂ, InvBl x → ∑ mo ∈ S, f mo * ∏ v ∈ mo.support, x v ^ mo v = 0) : ∀ mo ∈ S, f mo = 0 := by sorry
