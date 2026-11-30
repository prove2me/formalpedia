-- Prove2me | Theorems.hex_66.hex_d7.Thm_P2M_GlobalTheory_BK_BKDat_isHausdorff_Y__206296a4d6cc
-- name    : P2M_GlobalTheory_BK_BKDat_isHausdorff_Y__206296a4d6cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:46:42.246556+00:00
-- url     : https://prove2.me/theorems/66d7e7bc-dcb2-5e6b-bb78-2ad344d85594
-- title:
--   P2 M Global Theory BK BKDat is Hausdorff Y  206296a4d6cc: P2 M Global Theory BK BKDat is Hausdorff Y  206296a4d6cc
-- statement:
--   The P2 M Global Theory BK BKDat is Hausdorff Y  206296a4d6cc construction uses the P2 M Global Theory BK BKDat is Hausdorff Y  206296a4d6cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteTwistedInvariantLattice.lean#L109-L118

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
open GlobalTheory.BK.BKDat
variable (D : BKDat O K l e a ι η H)

theorem P2M_GlobalTheory_BK_BKDat_isHausdorff_Y__206296a4d6cc : IsHausdorff (Ideal.span {(l : O)}) D.Y' := by sorry

alias «GlobalTheory».«BK».«BKDat».«isHausdorff_Y'» := P2M_GlobalTheory_BK_BKDat_isHausdorff_Y__206296a4d6cc
