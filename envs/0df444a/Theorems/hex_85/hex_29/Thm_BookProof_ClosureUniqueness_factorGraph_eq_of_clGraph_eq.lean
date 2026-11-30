-- Prove2me | Theorems.hex_85.hex_29.Thm_BookProof_ClosureUniqueness_factorGraph_eq_of_clGraph_eq
-- name    : BookProof.ClosureUniqueness.factorGraph_eq_of_clGraph_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T11:42:52.061359+00:00
-- url     : https://prove2.me/theorems/8529a9e1-8b51-44b8-b1f4-3e95cafd808b
-- title:
--   `BookProof.ClosureUniqueness.factorGraph_eq_of_clGraph_eq` {T₁ : D₁ →ₗ[ℂ] F} {T₂ : D₂ →ₗ[ℂ] F} (h : clGraph T₁ = clGraph T₂) : factorGraph T₁ = factorGraph T₂
-- statement:
--   Prove the following Lean 4 theorem from `ChapterClosureUniqueness`.
--
--   `BookProof.ClosureUniqueness.factorGraph_eq_of_clGraph_eq` {T₁ : D₁ →ₗ[ℂ] F} {T₂ : D₂ →ₗ[ℂ] F} (h : clGraph T₁ = clGraph T₂) : factorGraph T₁ = factorGraph T₂
--
--   Formalization note: Lean 4 identifier `BookProof.ClosureUniqueness.factorGraph_eq_of_clGraph_eq`.

-- Generated from ChapterClosureUniqueness.lean — theorem BookProof.ClosureUniqueness.factorGraph_eq_of_clGraph_eq
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
open BookProof.EsaClosure
open BookProof.ClosureUniqueness



open BookProof.FarisLavine BookProof.EsaClosure

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D D₁ D₂ Dom Dom₁ Dom₂ : Submodule ℂ F}

theorem BookProof.ClosureUniqueness.factorGraph_eq_of_clGraph_eq {T₁ : D₁ →ₗ[ℂ] F} {T₂ : D₂ →ₗ[ℂ] F}
    (h : clGraph T₁ = clGraph T₂) : factorGraph T₁ = factorGraph T₂ := by sorry
