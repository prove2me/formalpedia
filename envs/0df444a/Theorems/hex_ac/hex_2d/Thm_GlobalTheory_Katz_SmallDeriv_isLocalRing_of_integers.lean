-- Prove2me | Theorems.hex_ac.hex_2d.Thm_GlobalTheory_Katz_SmallDeriv_isLocalRing_of_integers
-- name    : GlobalTheory.Katz.SmallDeriv.isLocalRing_of_integers
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:56:05.078582+00:00
-- url     : https://prove2.me/theorems/ac2db999-9112-5522-a7d7-c3a8f789fe9b
-- title:
--   Small Deriv: is Local Ring of integers
-- statement:
--   The Small Deriv construction uses the is Local Ring of integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L123-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L123-L136

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitCoeffOfCoboundarySmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.SmallDeriv

theorem GlobalTheory.Katz.SmallDeriv.isLocalRing_of_integers {C : Type} [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O]
    [Algebra O C] (hv : v.Integers O) : IsLocalRing O := by sorry
