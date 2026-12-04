-- Prove2me | Theorems.hex_c3.hex_d0.Thm_GlobalTheory_CocLift_mvPowerSeriesMap_evalTwoGroups
-- name    : GlobalTheory.CocLift.mvPowerSeriesMap_evalTwoGroups
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:02:49.147108+00:00
-- url     : https://prove2.me/theorems/c3d0c1da-45ba-526e-b327-b719fe28b341
-- title:
--   Coc Lift: mv Power Series Map eval Two Groups
-- statement:
--   The Coc Lift construction uses the mv Power Series Map eval Two Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricCocycleModIdealEqCoboundaryQuasiLog.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricCocycleModIdealEqCoboundaryQuasiLog.lean#L29-L36

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLog
import Theorems.hex_b8.hex_59.Thm_GlobalTheory_CobEdges_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_a8.hex_61.Thm_GlobalTheory_CobSymCoc_mvPowerSeriesMap_evalTwoGroups
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b9.hex_6d.Thm_GlobalTheory_LawUp_mvPowerSeriesMap_evalTwoGroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CocLift
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {τ : Type}

theorem GlobalTheory.CocLift.mvPowerSeriesMap_evalTwoGroups (h : R →+* S) (c : MvPowerSeries (Fin d ⊕ Fin d) R) (u v : Fin d → MvPowerSeries τ R)
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0) :
    map h (at2 c u v) = at2 (map h c) (fun i => map h (u i)) (fun i => map h (v i)) := by sorry
