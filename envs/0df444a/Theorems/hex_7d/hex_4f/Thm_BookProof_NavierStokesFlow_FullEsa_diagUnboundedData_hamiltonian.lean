-- Prove2me | Theorems.hex_7d.hex_4f.Thm_BookProof_NavierStokesFlow_FullEsa_diagUnboundedData_hamiltonian
-- name    : BookProof.NavierStokesFlow.FullEsa.diagUnboundedData_hamiltonian
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T08:14:47.747523+00:00
-- url     : https://prove2.me/theorems/7d4ff170-86a1-4650-b7e2-257f589f3bd2
-- title:
--   `BookProof.NavierStokesFlow.FullEsa.diagUnboundedData_hamiltonian` : diagUnboundedData.hamiltonian = diagOp (fun n => -(2 * (n : ℝ)))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFullEsa`.
--
--   `BookProof.NavierStokesFlow.FullEsa.diagUnboundedData_hamiltonian` : diagUnboundedData.hamiltonian = diagOp (fun n => -(2 * (n : ℝ)))
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FullEsa.diagUnboundedData_hamiltonian`.

-- Generated from ChapterNavierStokesFullEsa.lean — theorem BookProof.NavierStokesFlow.FullEsa.diagUnboundedData_hamiltonian
import Mathlib
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_e3.hex_c8.Def_ChapterAbelianDiagonalCountable
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.ChapterAbelianDiagonalCountable
open BookProof.NavierStokesFlow.DiagonalEsa
open BookProof.NavierStokesFlow.JacobiDeficiency
open BookProof.NavierStokesFlow.LpNat
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FullEsa


open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}
variable (d : NSFullData F)

theorem BookProof.NavierStokesFlow.FullEsa.diagUnboundedData_hamiltonian :
    diagUnboundedData.hamiltonian = diagOp (fun n => -(2 * (n : ℝ))) := by sorry
