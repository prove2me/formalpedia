-- Prove2me | Theorems.hex_97.hex_91.Thm_BookProof_FockNumberPreservingGap_shiftCol_apply
-- name    : BookProof.FockNumberPreservingGap.shiftCol_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T20:26:34.948201+00:00
-- url     : https://prove2.me/theorems/97918e5e-31d6-4e5b-8997-ce80be51b765
-- title:
--   `BookProof.FockNumberPreservingGap.shiftCol_apply` (col : ℕ → (ℕ →₀ ℂ)) (mu : ℝ) (k : ℕ) : shiftCol col mu k = col k - ((mu : ℝ) : ℂ) • numberCol k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockNumberPreservingGap`.
--
--   `BookProof.FockNumberPreservingGap.shiftCol_apply` (col : ℕ → (ℕ →₀ ℂ)) (mu : ℝ) (k : ℕ) : shiftCol col mu k = col k - ((mu : ℝ) : ℂ) • numberCol k
--
--   Formalization note: Lean 4 identifier `BookProof.FockNumberPreservingGap.shiftCol_apply`.

-- Generated from ChapterFockNumberPreservingGap.lean — theorem BookProof.FockNumberPreservingGap.shiftCol_apply
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
open BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FarisLavine BookProof.NavierStokesFlow

theorem BookProof.FockNumberPreservingGap.shiftCol_apply (col : ℕ → (ℕ →₀ ℂ)) (mu : ℝ) (k : ℕ) :
    shiftCol col mu k = col k - ((mu : ℝ) : ℂ) • numberCol k := by sorry
