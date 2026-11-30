-- Prove2me | Theorems.hex_9c.hex_1f.Thm_BookProof_TruncationGapLift_exists_galerkin_tail_decomp
-- name    : BookProof.TruncationGapLift.exists_galerkin_tail_decomp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T01:04:31.774988+00:00
-- url     : https://prove2.me/theorems/9c1f868f-3fc9-409f-82c4-443e014d34f6
-- title:
--   `BookProof.TruncationGapLift.exists_galerkin_tail_decomp` (b : HilbertBasis ℕ ℂ F) (m : ℕ) {v : F} (hv : v ∈ finiteModeDomain b) : ∃ x ∈ galerkinSpan b m, ∃ w ∈ tailSpan b m, v = x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterTruncationGapLift`.
--
--   `BookProof.TruncationGapLift.exists_galerkin_tail_decomp` (b : HilbertBasis ℕ ℂ F) (m : ℕ) {v : F} (hv : v ∈ finiteModeDomain b) : ∃ x ∈ galerkinSpan b m, ∃ w ∈ tailSpan b m, v = x + w
--
--   Formalization note: Lean 4 identifier `BookProof.TruncationGapLift.exists_galerkin_tail_decomp`.

-- Generated from ChapterTruncationGapLift.lean — theorem BookProof.TruncationGapLift.exists_galerkin_tail_decomp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Mathlib
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
open BookProof.HermiteGalerkin
open BookProof.TruncationGapLift


noncomputable section


open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.BandEnclosure
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.TruncationGapLift.exists_galerkin_tail_decomp (b : HilbertBasis ℕ ℂ F) (m : ℕ)
    {v : F} (hv : v ∈ finiteModeDomain b) :
    ∃ x ∈ galerkinSpan b m, ∃ w ∈ tailSpan b m, v = x + w := by sorry
