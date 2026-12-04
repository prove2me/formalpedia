-- Prove2me | Theorems.hex_8e.hex_80.Thm_GlobalTheory_WindowIso_iter_vec
-- name    : GlobalTheory.WindowIso.iter_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:03.219153+00:00
-- url     : https://prove2.me/theorems/8e806828-c2a1-5554-9701-6aa5fd87caa2
-- title:
--   Window Iso: iter vec
-- statement:
--   The Window Iso construction uses the iter vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L20-L29

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.WindowIso
variable {B : Type} [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.WindowIso.iter_vec (σ : B →+* B) (M : Matrix ι ι B) (n : ℕ) (w : ι → B) :
    (fun w : ι → B => M.mulVec fun j => σ (w j))^[n] w =
      (lft σ M n).mulVec fun j => σ^[n] (w j) := by sorry
