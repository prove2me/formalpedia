-- Prove2me | Theorems.hex_69.hex_6a.Thm_BookProof_NavierStokesFlow_LagrangianNS_flowUnitary_group
-- name    : BookProof.NavierStokesFlow.LagrangianNS.flowUnitary_group
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:17:34.961985+00:00
-- url     : https://prove2.me/theorems/696aa8c9-1563-4154-80ac-464c7cdc4eef
-- title:
--   `BookProof.NavierStokesFlow.LagrangianNS.flowUnitary_group` (s t : ℝ) : L.flowUnitary (s + t) = L.flowUnitary s * L.flowUnitary t
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesCauchy`.
--
--   `BookProof.NavierStokesFlow.LagrangianNS.flowUnitary_group` (s t : ℝ) : L.flowUnitary (s + t) = L.flowUnitary s * L.flowUnitary t
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.LagrangianNS.flowUnitary_group`.

-- Generated from ChapterNavierStokesCauchy.lean — theorem BookProof.NavierStokesFlow.LagrangianNS.flowUnitary_group
import Mathlib
import Definitions.hex_19.hex_bb.Def_ChapterNavierStokesCauchy
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow


open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : ℕ}
variable {n : ℕ} (d : NSTruncation n)
variable (L : LagrangianNS n)

theorem BookProof.NavierStokesFlow.LagrangianNS.flowUnitary_group (s t : ℝ) :
    L.flowUnitary (s + t) = L.flowUnitary s * L.flowUnitary t := by sorry
