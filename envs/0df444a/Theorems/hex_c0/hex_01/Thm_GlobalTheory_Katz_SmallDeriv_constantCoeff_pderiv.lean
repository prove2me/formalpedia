-- Prove2me | Theorems.hex_c0.hex_01.Thm_GlobalTheory_Katz_SmallDeriv_constantCoeff_pderiv
-- name    : GlobalTheory.Katz.SmallDeriv.constantCoeff_pderiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:55:54.688126+00:00
-- url     : https://prove2.me/theorems/c00177cb-a86f-5da8-a4b4-9ed3c2ad80e3
-- title:
--   Small Deriv: constant Coeff pderiv
-- statement:
--   The Small Deriv construction uses the constant Coeff pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L32-L34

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
variable {O : Type} [CommRing O] {d : ℕ}

theorem GlobalTheory.Katz.SmallDeriv.constantCoeff_pderiv {σ : Type} (i : σ) (f : MvPowerSeries σ O) :
    constantCoeff (pderiv O i f) = coeff (Finsupp.single i 1) f := by sorry
