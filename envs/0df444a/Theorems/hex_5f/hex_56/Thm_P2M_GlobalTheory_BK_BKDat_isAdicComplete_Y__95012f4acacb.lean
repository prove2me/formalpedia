-- Prove2me | Theorems.hex_5f.hex_56.Thm_P2M_GlobalTheory_BK_BKDat_isAdicComplete_Y__95012f4acacb
-- name    : P2M_GlobalTheory_BK_BKDat_isAdicComplete_Y__95012f4acacb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:27:17.349874+00:00
-- url     : https://prove2.me/theorems/5f56656a-9403-489d-98a0-0d58ef95d456
-- title:
--   P2 M Global Theory BK BKDat is Adic Complete Y  95012f4acacb: P2 M Global Theory BK BKDat is Adic Complete Y  95012f4acacb
-- statement:
--   The P2 M Global Theory BK BKDat is Adic Complete Y  95012f4acacb construction uses the P2 M Global Theory BK BKDat is Adic Complete Y  95012f4acacb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L201-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L201-L207

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteTwistedInvariantLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K]
variable [CompleteSpace K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}

theorem P2M_GlobalTheory_BK_BKDat_isAdicComplete_Y__95012f4acacb : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
    [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H),
    IsAdicComplete (Ideal.span {(l : O)}) D.Y' := by sorry

alias «GlobalTheory».«BK».«BKDat».«isAdicComplete_Y'» := P2M_GlobalTheory_BK_BKDat_isAdicComplete_Y__95012f4acacb
