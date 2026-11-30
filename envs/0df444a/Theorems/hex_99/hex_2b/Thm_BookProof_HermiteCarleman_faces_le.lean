-- Prove2me | Theorems.hex_99.hex_2b.Thm_BookProof_HermiteCarleman_faces_le
-- name    : BookProof.HermiteCarleman.faces_le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:23:53.618645+00:00
-- url     : https://prove2.me/theorems/992b84b7-17c1-4ea6-ac72-b663bc1a9d11
-- title:
--   `BookProof.HermiteCarleman.faces_le` {B : ℝ} (hbes : ∀ F : Finset (Fin d →₀ ℕ), ∑ a ∈ F, ‖u a‖ ^ 2 ≤ B) (i : Fin d) (M : ℕ) : ∑ N ∈ Finset.range M, ∑ a ∈ face d N...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteCarlemanEsa`.
--
--   `BookProof.HermiteCarleman.faces_le` {B : ℝ} (hbes : ∀ F : Finset (Fin d →₀ ℕ), ∑ a ∈ F, ‖u a‖ ^ 2 ≤ B) (i : Fin d) (M : ℕ) : ∑ N ∈ Finset.range M, ∑ a ∈ face d N i, ‖u a‖ ^ 2 ≤ B
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteCarleman.faces_le`.

-- Generated from ChapterHermiteCarlemanEsa.lean — theorem BookProof.HermiteCarleman.faces_le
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

theorem BookProof.HermiteCarleman.faces_le {B : ℝ}
    (hbes : ∀ F : Finset (Fin d →₀ ℕ), ∑ a ∈ F, ‖u a‖ ^ 2 ≤ B) (i : Fin d) (M : ℕ) :
    ∑ N ∈ Finset.range M, ∑ a ∈ face d N i, ‖u a‖ ^ 2 ≤ B := by sorry
