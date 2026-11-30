-- Prove2me | Theorems.hex_c9.hex_d9.Thm_GlobalTheory_GenericCentre_trdegGe_of_le_trdeg
-- name    : GlobalTheory.GenericCentre.trdegGe_of_le_trdeg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:48:28.337952+00:00
-- url     : https://prove2.me/theorems/c9d9f8e1-1e27-5b8b-91e0-f07a7c7d70ee
-- title:
--   Generic Centre: trdeg Ge of le trdeg
-- statement:
--   The Generic Centre construction uses the trdeg Ge of le trdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingPrimeDominance.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingPrimeDominance.lean#L11-L25

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.GenericCentre

theorem GlobalTheory.GenericCentre.trdegGe_of_le_trdeg {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] (g : L →+* M) {d : ℕ}
    (hd : (d : Cardinal) ≤ Algebra.trdeg k L) : TrdegGe M d := by sorry
