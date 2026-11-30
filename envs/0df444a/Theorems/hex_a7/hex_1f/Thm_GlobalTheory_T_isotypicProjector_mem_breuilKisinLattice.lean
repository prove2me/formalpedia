-- Prove2me | Theorems.hex_a7.hex_1f.Thm_GlobalTheory_T_isotypicProjector_mem_breuilKisinLattice
-- name    : GlobalTheory.T.isotypicProjector_mem_breuilKisinLattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:20:59.082359+00:00
-- url     : https://prove2.me/theorems/a71fe645-31d3-503c-bc12-78718f6a1708
-- title:
--   T: isotypic Projector mem breuil Kisin Lattice
-- statement:
--   The T construction uses the isotypic Projector mem breuil Kisin Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicProjectorMemBreuilKisinLatticeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicProjectorMemBreuilKisinLatticeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cf.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemBreuilKisinLattice
import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_65.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemBreuilKisinLatticeStatement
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

theorem GlobalTheory.T.isotypicProjector_mem_breuilKisinLattice : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (P : PhiMod O K l e a ι) (Δ : Descent P) (c : ZMod e) (v : Vec K a ι), v ∈ P.L → GlobalTheory.CokerL.isoProj Δ c v ∈ P.L := by sorry
