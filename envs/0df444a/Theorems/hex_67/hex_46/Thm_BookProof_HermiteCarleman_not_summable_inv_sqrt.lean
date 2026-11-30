-- Prove2me | Theorems.hex_67.hex_46.Thm_BookProof_HermiteCarleman_not_summable_inv_sqrt
-- name    : BookProof.HermiteCarleman.not_summable_inv_sqrt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:24:44.958872+00:00
-- url     : https://prove2.me/theorems/6746e43d-a9c6-49b6-9eae-01456374bc3c
-- title:
--   `BookProof.HermiteCarleman.not_summable_inv_sqrt` : ¬ Summable (fun N : ℕ => (Real.sqrt ((N : ℝ) + 1))⁻¹)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteCarlemanEsa`.
--
--   `BookProof.HermiteCarleman.not_summable_inv_sqrt` : ¬ Summable (fun N : ℕ => (Real.sqrt ((N : ℝ) + 1))⁻¹)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteCarleman.not_summable_inv_sqrt`.

-- Generated from ChapterHermiteCarlemanEsa.lean — theorem BookProof.HermiteCarleman.not_summable_inv_sqrt
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_d6.hex_43.Def_ChapterHermiteCarlemanEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.HermiteCarleman



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

variable {u : (Fin d →₀ ℕ) → ℂ} {lam : (Fin d →₀ ℕ) → ℝ} {amp : Fin d → ℂ} {z : ℂ}

theorem BookProof.HermiteCarleman.not_summable_inv_sqrt : ¬ Summable (fun N : ℕ => (Real.sqrt ((N : ℝ) + 1))⁻¹) := by sorry
