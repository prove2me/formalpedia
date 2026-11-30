-- Prove2me | Theorems.hex_ba.hex_aa.Thm_BookProof_NavierStokesFlow_FullEsa_latticeFullHamiltonianCLM_ne_zero
-- name    : BookProof.NavierStokesFlow.FullEsa.latticeFullHamiltonianCLM_ne_zero
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:18:55.040853+00:00
-- url     : https://prove2.me/theorems/baaa71a3-e709-44e4-96e9-2cfb9f59cf6e
-- title:
--   `BookProof.NavierStokesFlow.FullEsa.latticeFullHamiltonianCLM_ne_zero` : latticeFullHamiltonianCLM (fun _ => constField 1) 1 ≠ 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFullEsa`.
--
--   `BookProof.NavierStokesFlow.FullEsa.latticeFullHamiltonianCLM_ne_zero` : latticeFullHamiltonianCLM (fun _ => constField 1) 1 ≠ 0
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FullEsa.latticeFullHamiltonianCLM_ne_zero`.

-- Generated from ChapterNavierStokesFullEsa.lean — theorem BookProof.NavierStokesFlow.FullEsa.latticeFullHamiltonianCLM_ne_zero
import Mathlib
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_f3.hex_65.Def_ChapterContinuityUnitary
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.ChapterContinuityUnitary
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FullEsa


open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}
variable (d : NSFullData F)

theorem BookProof.NavierStokesFlow.FullEsa.latticeFullHamiltonianCLM_ne_zero :
    latticeFullHamiltonianCLM (fun _ => constField 1) 1 ≠ 0 := by sorry
