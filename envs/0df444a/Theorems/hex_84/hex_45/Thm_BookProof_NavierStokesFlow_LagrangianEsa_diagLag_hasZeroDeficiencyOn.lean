-- Prove2me | Theorems.hex_84.hex_45.Thm_BookProof_NavierStokesFlow_LagrangianEsa_diagLag_hasZeroDeficiencyOn
-- name    : BookProof.NavierStokesFlow.LagrangianEsa.diagLag_hasZeroDeficiencyOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:20:45.728977+00:00
-- url     : https://prove2.me/theorems/8445e745-05a8-43b1-a8d5-562828f2a54d
-- title:
--   `BookProof.NavierStokesFlow.LagrangianEsa.diagLag_hasZeroDeficiencyOn` : diagLagUnbounded.hFull = diagOp (fun n => (1 / 2) * (n : ℝ) ^ 2)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesLagrangianEsa`.
--
--   `BookProof.NavierStokesFlow.LagrangianEsa.diagLag_hasZeroDeficiencyOn` : diagLagUnbounded.hFull = diagOp (fun n => (1 / 2) * (n : ℝ) ^ 2)
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.LagrangianEsa.diagLag_hasZeroDeficiencyOn`.

-- Generated from ChapterNavierStokesLagrangianEsa.lean — theorem BookProof.NavierStokesFlow.LagrangianEsa.diagLag_hasZeroDeficiencyOn
import Mathlib
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Definitions.hex_e3.hex_c8.Def_ChapterAbelianDiagonalCountable
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.ChapterAbelianDiagonalCountable
open BookProof.NavierStokesFlow.DiagonalEsa
open BookProof.NavierStokesFlow.JacobiDeficiency
open BookProof.NavierStokesFlow.LpNat
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LagrangianEsa




open FullEsa

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (L : LagrangianFullData F)
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem BookProof.NavierStokesFlow.LagrangianEsa.diagLag_hasZeroDeficiencyOn :
    diagLagUnbounded.hFull = diagOp (fun n => (1 / 2) * (n : ℝ) ^ 2) := by sorry
