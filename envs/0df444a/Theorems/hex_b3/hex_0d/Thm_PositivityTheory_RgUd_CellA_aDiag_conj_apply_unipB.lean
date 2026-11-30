-- Prove2me | Theorems.hex_b3.hex_0d.Thm_PositivityTheory_RgUd_CellA_aDiag_conj_apply_unipB
-- name    : PositivityTheory.RgUd.CellA.aDiag_conj_apply_unipB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:52:40.341111+00:00
-- url     : https://prove2.me/theorems/b30d543d-34ff-5fdf-892f-180dfbc4426e
-- title:
--   Cell A: a Diag conj apply unip B
-- statement:
--   The Cell A construction uses the a Diag conj apply unip B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L147-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L147-L159

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {r m : ℕ}
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open ValuativeRel GroundTheory.Automorphic.GLnLocal

theorem PositivityTheory.RgUd.CellA.aDiag_conj_apply_unipB (N n : ℕ) (z : kˣ) {u : GL (Fin N) k} (hu : u ∈ unipB k (Fin N)) (i j : Fin N) :
    ((aDiag k N n z * u * (aDiag k N n z)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
      (if (i : ℕ) < n ∧ ¬ (j : ℕ) < n then (z : k) else 1) * (u : Matrix (Fin N) (Fin N) k) i j := by sorry
