-- Prove2me | Theorems.hex_d4.hex_1e.Thm_BookProof_ShiftedQuadratic_pgFunT_apply_sum
-- name    : BookProof.ShiftedQuadratic.pgFunT_apply_sum
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:44:01.761405+00:00
-- url     : https://prove2.me/theorems/d41ec18d-e3ee-4967-91a9-15aa6111f0f6
-- title:
--   `BookProof.ShiftedQuadratic.pgFunT_apply_sum` {ι : Type*} (a k : Vd d) (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℂ) (x : Vd d) : pgFunT a k (∑ v ∈ s, f v) x = ∑ v ∈ s, pgFunT a
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticEsa`.
--
--   `BookProof.ShiftedQuadratic.pgFunT_apply_sum` {ι : Type*} (a k : Vd d) (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℂ) (x : Vd d) : pgFunT a k (∑ v ∈ s, f v) x = ∑ v ∈ s, pgFunT a k (f v) x
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadratic.pgFunT_apply_sum`.

-- Generated from ChapterShiftedQuadraticEsa.lean — theorem BookProof.ShiftedQuadratic.pgFunT_apply_sum
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.HermiteProductCore
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic



open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic
open BookProof.ShiftedHermiteCore
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ShiftedQuadratic.pgFunT_apply_sum {ι : Type*} (a k : Vd d) (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℂ) (x : Vd d) :
    pgFunT a k (∑ v ∈ s, f v) x = ∑ v ∈ s, pgFunT a k (f v) x := by sorry
