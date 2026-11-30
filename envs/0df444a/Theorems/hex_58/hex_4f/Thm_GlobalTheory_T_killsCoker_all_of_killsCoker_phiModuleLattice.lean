-- Prove2me | Theorems.hex_58.hex_4f.Thm_GlobalTheory_T_killsCoker_all_of_killsCoker_phiModuleLattice
-- name    : GlobalTheory.T.killsCoker_all_of_killsCoker_phiModuleLattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:04:46.807326+00:00
-- url     : https://prove2.me/theorems/584fd03e-c33f-4da7-a4f2-d42e48f48e06
-- title:
--   T: kills Coker all of kills Coker phi Module Lattice
-- statement:
--   The T construction uses the kills Coker all of kills Coker phi Module Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KillsCokerAllOfKillsCokerPhiModuleLatticeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KillsCokerAllOfKillsCokerPhiModuleLatticeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KillsCokerAllOfKillsCokerPhiModuleLattice
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_64.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KillsCokerAllOfKillsCokerPhiModuleLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.killsCoker_all_of_killsCoker_phiModuleLattice : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (κ : Type) [Fintype κ] [DecidableEq κ] (η H : ℕ) (D₁ : BKDat O K l e a ι η H) (D₂ : BKDat O K l e a κ η H) (F : BKHom D₁ D₂), ∀ r : ℕ, GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.KillsCoker F.app (l ^ r) D₁.L D₂.L → GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.KillsAll F (l ^ r) := by sorry
