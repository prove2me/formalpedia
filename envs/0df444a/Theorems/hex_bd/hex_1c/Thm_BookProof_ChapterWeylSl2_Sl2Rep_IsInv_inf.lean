-- Prove2me | Theorems.hex_bd.hex_1c.Thm_BookProof_ChapterWeylSl2_Sl2Rep_IsInv_inf
-- name    : BookProof.ChapterWeylSl2.Sl2Rep.IsInv.inf
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T17:51:27.212391+00:00
-- url     : https://prove2.me/theorems/bd1cd0c7-52fd-4050-9b79-a6dc4fb8735f
-- title:
--   `BookProof.ChapterWeylSl2.Sl2Rep.IsInv.inf` {R : Sl2Rep V} {U W : Submodule ℂ V} (hU : R.IsInv U) (hW : R.IsInv W) : R.IsInv (U ⊓ W)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterWeylSl2`.
--
--   `BookProof.ChapterWeylSl2.Sl2Rep.IsInv.inf` {R : Sl2Rep V} {U W : Submodule ℂ V} (hU : R.IsInv U) (hW : R.IsInv W) : R.IsInv (U ⊓ W)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterWeylSl2.Sl2Rep.IsInv.inf`.

-- Generated from ChapterWeylSl2.lean — theorem BookProof.ChapterWeylSl2.Sl2Rep.IsInv.inf
import Mathlib
import Definitions.hex_c0.hex_6c.Def_ChapterWeylSl2
import Definitions.hex_c3.hex_be.Def_ChapterDoubleSlit
import Definitions.hex_0a.hex_eb.Def_ChapterGleasonPureMixed
open BookProof.ChapterDoubleSlit
open BookProof.ChapterGleasonPureMixed
open BookProof.ChapterWeylSl2



universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

variable (R : Sl2Rep V)
variable {R}
variable {R : Sl2Rep V}

theorem BookProof.ChapterWeylSl2.Sl2Rep.IsInv.inf {R : Sl2Rep V} {U W : Submodule ℂ V} (hU : R.IsInv U) (hW : R.IsInv W) :
    R.IsInv (U ⊓ W) := by sorry
