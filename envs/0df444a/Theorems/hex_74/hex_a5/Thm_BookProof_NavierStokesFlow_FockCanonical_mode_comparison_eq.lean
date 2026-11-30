-- Prove2me | Theorems.hex_74.hex_a5.Thm_BookProof_NavierStokesFlow_FockCanonical_mode_comparison_eq
-- name    : BookProof.NavierStokesFlow.FockCanonical.mode_comparison_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-02T21:49:36.292847+00:00
-- url     : https://prove2.me/theorems/74a569e5-ffb7-4186-a19b-3adb802bfe34
-- title:
--   (i : Fin d) (hκ : 0 ≤ κ i) : (mom κ i).comp (mom κ i) + (drift κ i).comp (drift κ i) = (κ i : ℂ) • ((cre i).comp (ann i) + (ann i).comp (cre i))
-- statement:
--   Lean 4 theorem `BookProof.NavierStokesFlow.FockCanonical.mode_comparison_eq` (module `BookProof.NavierStokesFlow`), source chapter `BookProof/ChapterNavierStokesFlow.lean`.
-- source:
--   https://github.com/leonardopedrio/timepiece/blob/61595bc/BookProof/ChapterNavierStokesFlow.lean

-- Generated from ChapterNavierStokesFockCanonical.lean — theorem BookProof.NavierStokesFlow.FockCanonical.mode_comparison_eq
import Mathlib
import Definitions.hex_2a.hex_b4.Def_ChapterNavierStokesFockCanonical
import Definitions.hex_41.hex_a3.Def_ChapterBosonicCCR
import Definitions.hex_2c.hex_26.Def_ChapterNavierStokesCanonicalVector
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_65.hex_6c.Def_ChapterNavierStokesFockManyMode
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.Bosonic
open BookProof.NavierStokesFlow.CanonicalVector
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockCanonical

variable {d : ℕ} {κ : Fin d → ℝ}


open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato ShiftHamiltonian FockManyMode HermiteCanonical

theorem BookProof.NavierStokesFlow.FockCanonical.mode_comparison_eq (i : Fin d) (hκ : 0 ≤ κ i) :
    (mom κ i).comp (mom κ i) + (drift κ i).comp (drift κ i)
      = (κ i : ℂ) • ((cre i).comp (ann i) + (ann i).comp (cre i)) := by sorry
