-- Prove2me | Theorems.hex_b7.hex_e5.Thm_BookProof_DirectSumEsa_hasZeroDeficiencyOn_of_essentiallySelfAdjointOn
-- name    : BookProof.DirectSumEsa.hasZeroDeficiencyOn_of_essentiallySelfAdjointOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T23:03:04.15269+00:00
-- url     : https://prove2.me/theorems/b7e57868-49b4-49f3-aac1-fddd5d003928
-- title:
--   `BookProof.DirectSumEsa.hasZeroDeficiencyOn_of_essentiallySelfAdjointOn` {Dom : Submodule ℂ F} (A : Dom →ₗ[ℂ] Dom) (h : EssentiallySelfAdjointOn Dom (Dom.subtype.comp A)) : HasZero
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDirectSumEsa`.
--
--   `BookProof.DirectSumEsa.hasZeroDeficiencyOn_of_essentiallySelfAdjointOn` {Dom : Submodule ℂ F} (A : Dom →ₗ[ℂ] Dom) (h : EssentiallySelfAdjointOn Dom (Dom.subtype.comp A)) : HasZeroDeficiencyOn Dom A
--
--   Formalization note: Lean 4 identifier `BookProof.DirectSumEsa.hasZeroDeficiencyOn_of_essentiallySelfAdjointOn`.

-- Generated from ChapterDirectSumEsa.lean — theorem BookProof.DirectSumEsa.hasZeroDeficiencyOn_of_essentiallySelfAdjointOn
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
open BookProof.DirectSumEsa


open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]

variable {D : ∀ i, Submodule ℂ (G i)}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
open BookProof.NavierStokesFlow

theorem BookProof.DirectSumEsa.hasZeroDeficiencyOn_of_essentiallySelfAdjointOn {Dom : Submodule ℂ F}
    (A : Dom →ₗ[ℂ] Dom) (h : EssentiallySelfAdjointOn Dom (Dom.subtype.comp A)) :
    HasZeroDeficiencyOn Dom A := by sorry
