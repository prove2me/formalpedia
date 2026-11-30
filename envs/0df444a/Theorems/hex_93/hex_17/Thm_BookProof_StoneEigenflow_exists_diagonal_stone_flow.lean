-- Prove2me | Theorems.hex_93.hex_17.Thm_BookProof_StoneEigenflow_exists_diagonal_stone_flow
-- name    : BookProof.StoneEigenflow.exists_diagonal_stone_flow
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T15:47:30.131135+00:00
-- url     : https://prove2.me/theorems/9317e7af-4b98-40e3-8096-0d48009a18d7
-- title:
--   `BookProof.StoneEigenflow.exists_diagonal_stone_flow` [CompleteSpace F] {D : Submodule ℂ F} (Hc : D →ₗ[ℂ] F) (hdense : Dense ((D : Submodule ℂ F) : Set F)) (hsym : SymmetricOn D Hc
-- statement:
--   Prove the following Lean 4 theorem from `ChapterStoneEigenflow`.
--
--   `BookProof.StoneEigenflow.exists_diagonal_stone_flow` [CompleteSpace F] {D : Submodule ℂ F} (Hc : D →ₗ[ℂ] F) (hdense : Dense ((D : Submodule ℂ F) : Set F)) (hsym : SymmetricOn D Hc) (hesa : EssentiallySelfAdjointOn D Hc) {ι : Type*} (psi : ι → D) (lam : ι → ℝ) (hev : ∀ α, Hc (psi α) = ((lam α : ℝ) : ℂ) • ((psi α : F))) : ∃ (T : UnboundedSelfAdjoint F) (U : ℝ → (F →L[ℂ] F)), IsSelfAdjointExtension Hc T.op ∧ IsStoneFlow T U ∧ ∀ (α : ι) (t : ℝ), U t ((psi α : F)) = Complex.exp (-(Complex.I * lam α * t)) • ((psi α : F))
--
--   Formalization note: Lean 4 identifier `BookProof.StoneEigenflow.exists_diagonal_stone_flow`.

-- Generated from ChapterStoneEigenflow.lean — theorem BookProof.StoneEigenflow.exists_diagonal_stone_flow
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_33.hex_5e.Def_ChapterStoneEigenflow
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.EsaClosure
open BookProof.StoneBridge
open BookProof.StoneEigenflow


open scoped InnerProductSpace


open BookProof.ChapterUnitaryTransport BookProof.EsaClosure BookProof.FarisLavine
open BookProof.ChapterStoneResolvent BookProof.StoneBridge

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.StoneEigenflow.exists_diagonal_stone_flow [CompleteSpace F] {D : Submodule ℂ F} (Hc : D →ₗ[ℂ] F)
    (hdense : Dense ((D : Submodule ℂ F) : Set F)) (hsym : SymmetricOn D Hc)
    (hesa : EssentiallySelfAdjointOn D Hc) {ι : Type*} (psi : ι → D) (lam : ι → ℝ)
    (hev : ∀ α, Hc (psi α) = ((lam α : ℝ) : ℂ) • ((psi α : F))) :
    ∃ (T : UnboundedSelfAdjoint F) (U : ℝ → (F →L[ℂ] F)),
      IsSelfAdjointExtension Hc T.op ∧ IsStoneFlow T U ∧
        ∀ (α : ι) (t : ℝ),
          U t ((psi α : F)) = Complex.exp (-(Complex.I * lam α * t)) • ((psi α : F)) := by sorry
