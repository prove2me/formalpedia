-- Prove2me | Theorems.hex_52.hex_e3.Thm_GlobalTheory_T_mapPowerSeriesFamilyToFractions_formalGroupLawNatMultiple
-- name    : GlobalTheory.T.mapPowerSeriesFamilyToFractions_formalGroupLawNatMultiple
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:37:27.493949+00:00
-- url     : https://prove2.me/theorems/52e38866-07be-5ff7-98aa-a98fa3e9d35c
-- title:
--   T: map Power Series Family To Fractions formal Group Law Nat Multiple
-- statement:
--   The T construction uses the map Power Series Family To Fractions formal Group Law Nat Multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapPowerSeriesFamilyToFractionsFormalGroupLawNatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapPowerSeriesFamilyToFractionsFormalGroupLawNatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPowerSeriesFamilyToFractionsFormalGroupLawNat
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPowerSeriesFamilyToFractionsFormalGroupLawNatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mapPowerSeriesFamilyToFractions_formalGroupLawNatMultiple : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → ∀ n : ℕ, up S (nmul μ n) = nmul (up S μ) n := by sorry
