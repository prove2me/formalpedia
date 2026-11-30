-- Prove2me | Theorems.hex_d4.hex_92.Thm_BookProof_WallEsaBddBelow_wallHam_essentiallySelfAdjoint_of_bddBelow
-- name    : BookProof.WallEsaBddBelow.wallHam_essentiallySelfAdjoint_of_bddBelow
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-18T03:31:42.284264+00:00
-- url     : https://prove2.me/theorems/d492e7c3-3813-43ce-9ef7-4b62e6456ae8
-- title:
--   `BookProof.WallEsaBddBelow.wallHam_essentiallySelfAdjoint_of_bddBelow` (V : ℝ → ℝ) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) {c : ℝ} (hVc : ∀ x, -c ≤ V x) :...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterWallEsaBddBelow`.
--
--   `BookProof.WallEsaBddBelow.wallHam_essentiallySelfAdjoint_of_bddBelow` (V : ℝ → ℝ) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) {c : ℝ} (hVc : ∀ x, -c ≤ V x) : EssentiallySelfAdjointOn (ccDomain ℝ) (wallHam V hV)
--
--   Formalization note: Lean 4 identifier `BookProof.WallEsaBddBelow.wallHam_essentiallySelfAdjoint_of_bddBelow`.

-- Generated from ChapterWallEsaBddBelow.lean — theorem BookProof.WallEsaBddBelow.wallHam_essentiallySelfAdjoint_of_bddBelow
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_85.hex_0c.Def_ChapterKatoRellichDeficiency
import Definitions.hex_c1.hex_a9.Def_ChapterKatoRellichDeficiencyCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_9f.hex_bb.Def_ChapterWallEsaBddBelow
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
open BookProof.ScalaronEsa
open BookProof.ScalaronWallEsa
open BookProof.WallEsaBddBelow



open MeasureTheory SchwartzMap Set
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.KatoRellich BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.WallEsaBddBelow.wallHam_essentiallySelfAdjoint_of_bddBelow (V : ℝ → ℝ)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) {c : ℝ} (hVc : ∀ x, -c ≤ V x) :
    EssentiallySelfAdjointOn (ccDomain ℝ) (wallHam V hV) := by sorry
