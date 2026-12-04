-- Prove2me | Theorems.hex_c1.hex_fe.Thm_GlobalTheory_Katz_SmallDeriv_pderiv_right_formalGroupLawCoboundaryOne
-- name    : GlobalTheory.Katz.SmallDeriv.pderiv_right_formalGroupLawCoboundaryOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:25:44.097604+00:00
-- url     : https://prove2.me/theorems/c1fe9ca2-4373-5715-afd0-b975c34702a1
-- title:
--   Small Deriv: pderiv right formal Group Law Coboundary One
-- statement:
--   The Small Deriv construction uses the pderiv right formal Group Law Coboundary One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L40-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L40-L62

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

theorem GlobalTheory.Katz.SmallDeriv.pderiv_right_formalGroupLawCoboundaryOne (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O) (hμ : ∀ i, constantCoeff (μ i) = 0)
    (t : MvPowerSeries (Fin d) O) (j : Fin d) :
    pderiv O (Sum.inr j) (cob1 μ t) =
      (∑ s, subst μ (pderiv O s t) * pderiv O (Sum.inr j) (μ s)) - inR (pderiv O j t) := by sorry
