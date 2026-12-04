-- Prove2me | Theorems.hex_6a.hex_e2.Thm_GlobalTheory_Katz_SmallDeriv_constantCoeff_subst_of
-- name    : GlobalTheory.Katz.SmallDeriv.constantCoeff_subst_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:29:33.617703+00:00
-- url     : https://prove2.me/theorems/6ae208a1-e5bf-540e-8d05-cac7167c3d9d
-- title:
--   Small Deriv: constant Coeff subst of
-- statement:
--   The Small Deriv construction uses the constant Coeff subst of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L23-L30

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

theorem GlobalTheory.Katz.SmallDeriv.constantCoeff_subst_of {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ O}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ O) :
    constantCoeff (subst a f) = constantCoeff f := by sorry
