-- Prove2me | Theorems.hex_9e.hex_e9.Thm_GlobalTheory_LiftLaw_coeff_cmap
-- name    : GlobalTheory.LiftLaw.coeff_cmap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:48:08.282483+00:00
-- url     : https://prove2.me/theorems/9ee9f772-2239-5141-9c12-df8dc46e758b
-- title:
--   Lift Law: coeff cmap
-- statement:
--   The Lift Law construction uses the coeff cmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormalGroupLawLiftOfSurjective.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormalGroupLawLiftOfSurjective.lean#L15-L16

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_6b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSinglePair
import Definitions.hex_de.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumElimPowerSeriesSwapVariableGroups
import Definitions.hex_e2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLiftOfSurjective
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
open GlobalTheory GlobalTheory.LiftLaw

theorem GlobalTheory.LiftLaw.coeff_cmap {σ R S : Type} [CommRing R] [CommRing S] (g : R → S) (f : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    coeff α (cmap g f) = g (coeff α f) := by sorry
