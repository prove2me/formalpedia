-- Prove2me | Theorems.hex_87.hex_a4.Thm_GlobalTheory_CoeffComplete_small_of_coord_small
-- name    : GlobalTheory.CoeffComplete.small_of_coord_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:58:55.291171+00:00
-- url     : https://prove2.me/theorems/87a4bfd8-b318-5a48-8512-8c437d4b0e07
-- title:
--   Coeff Complete: small of coord small
-- statement:
--   The Coeff Complete construction uses the small of coord small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceOfFinitePadicIntUnitBall.lean#L41-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceOfFinitePadicIntUnitBall.lean#L41-L56

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_d9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceOfFinitePadicIntUnitBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CoeffComplete
open Filter Topology
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[l] O)

theorem GlobalTheory.CoeffComplete.small_of_coord_small (y : O) (k : ℕ) (h : ‖b.equivFun y‖ ≤ ‖(l : ℤ_[l])‖ ^ k) :
    ‖algebraMap O K y‖ ≤ ‖(l : K)‖ ^ k := by sorry
