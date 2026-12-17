-- Prove2me | Theorems.hex_c6.hex_f6.Thm_UpperTheory_quotient_separated_of_trace_unit_crt
-- name    : UpperTheory.quotient_separated_of_trace_unit_crt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:32.767435+00:00
-- url     : https://prove2.me/theorems/c6f6ad55-aedd-5efc-9f7b-6407be7f69e7
-- title:
--   Upper Theory: quotient separated of trace unit crt
-- statement:
--   The Upper Theory construction uses the quotient separated of trace unit crt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/QuotientSeparatedOfTraceUnitCrt.lean#L11-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/QuotientSeparatedOfTraceUnitCrt.lean#L11-L65

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_e8.hex_8c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientSeparatedOfTraceUnitCrt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.Int.Geo
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo

theorem UpperTheory.quotient_separated_of_trace_unit_crt :
    GPull → QComp → QIso → QUniq → TrEta → TrEtaPt → TrUnit → CongCRT → BaseSep := by sorry
