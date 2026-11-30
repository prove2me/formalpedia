-- Prove2me | Theorems.hex_54.hex_24.Thm_BookProof_HermiteCarleman_sub_add_single
-- name    : BookProof.HermiteCarleman.sub_add_single
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:21:04.272314+00:00
-- url     : https://prove2.me/theorems/54244253-75f8-4851-bf7d-6961c2b305a3
-- title:
--   `BookProof.HermiteCarleman.sub_add_single` {d : ℕ} {i : Fin d} {a : Fin d →₀ ℕ} (h : a i ≠ 0) : (a - Finsupp.single i 1) + Finsupp.single i 1 = a
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteCarlemanEsa`.
--
--   `BookProof.HermiteCarleman.sub_add_single` {d : ℕ} {i : Fin d} {a : Fin d →₀ ℕ} (h : a i ≠ 0) : (a - Finsupp.single i 1) + Finsupp.single i 1 = a
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteCarleman.sub_add_single`.

-- Generated from ChapterHermiteCarlemanEsa.lean — theorem BookProof.HermiteCarleman.sub_add_single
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

theorem BookProof.HermiteCarleman.sub_add_single {d : ℕ} {i : Fin d} {a : Fin d →₀ ℕ} (h : a i ≠ 0) :
    (a - Finsupp.single i 1) + Finsupp.single i 1 = a := by sorry
