-- Prove2me | Theorems.hex_8b.hex_ce.Thm_BookProof_FockNumberPreservingGap_isPosCol_shiftCol_diagCol
-- name    : BookProof.FockNumberPreservingGap.isPosCol_shiftCol_diagCol
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T20:44:58.678051+00:00
-- url     : https://prove2.me/theorems/8bceaf0a-31b9-49ff-8c97-10b5b4dd1c90
-- title:
--   `BookProof.FockNumberPreservingGap.isPosCol_shiftCol_diagCol` {e : ℕ → ℝ} {mu : ℝ} (he : ∀ k, mu ≤ e k) : IsPosCol (shiftCol (diagCol e) mu)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockNumberPreservingGap`.
--
--   `BookProof.FockNumberPreservingGap.isPosCol_shiftCol_diagCol` {e : ℕ → ℝ} {mu : ℝ} (he : ∀ k, mu ≤ e k) : IsPosCol (shiftCol (diagCol e) mu)
--
--   Formalization note: Lean 4 identifier `BookProof.FockNumberPreservingGap.isPosCol_shiftCol_diagCol`.

-- Generated from ChapterFockNumberPreservingGap.lean — theorem BookProof.FockNumberPreservingGap.isPosCol_shiftCol_diagCol
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.FockNumberPreservingGap


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FarisLavine BookProof.NavierStokesFlow

theorem BookProof.FockNumberPreservingGap.isPosCol_shiftCol_diagCol {e : ℕ → ℝ} {mu : ℝ} (he : ∀ k, mu ≤ e k) :
    IsPosCol (shiftCol (diagCol e) mu) := by sorry
