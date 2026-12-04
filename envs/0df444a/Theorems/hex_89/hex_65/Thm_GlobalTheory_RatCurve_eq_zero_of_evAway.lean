-- Prove2me | Theorems.hex_89.hex_65.Thm_GlobalTheory_RatCurve_eq_zero_of_evAway
-- name    : GlobalTheory.RatCurve.eq_zero_of_evAway
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:24:38.078974+00:00
-- url     : https://prove2.me/theorems/8965fa54-0165-5fad-9b7d-3be628ee93c8
-- title:
--   Rat Curve: eq zero of ev Away
-- statement:
--   The Rat Curve construction uses the eq zero of ev Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonconstantRationalCurveNonproperGroup.lean#L177-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonconstantRationalCurveNonproperGroup.lean#L177-L190

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinity
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonconstantRationalCurveNonproperGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RatCurve
open GlobalTheory.SS GlobalTheory.SS.ArcInf
variable {k : Type} [Field k]

theorem GlobalTheory.RatCurve.eq_zero_of_evAway [Infinite k] {Pd : Polynomial k} (hPd : Pd ≠ 0) (x : Localization.Away Pd)
    (hx : ∀ t (ht : Pd.eval t ≠ 0), evAway Pd t ht x = 0) : x = 0 := by sorry
