-- Prove2me | Theorems.hex_7c.hex_46.Thm_BookProof_StoneEigenflow_isSelfAdjointExtension_eigenvector
-- name    : BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T15:47:07.850667+00:00
-- url     : https://prove2.me/theorems/7c467232-f243-4bf9-9ac8-715b7ead6890
-- title:
--   `BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector` {D Dom : Submodule ℂ F} {Hc : D →ₗ[ℂ] F} {A : Dom →ₗ[ℂ] F} (h : IsSelfAdjointExtension Hc A) (x : D) {lam : ℂ} (hx : H
-- statement:
--   Prove the following Lean 4 theorem from `ChapterStoneEigenflow`.
--
--   `BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector` {D Dom : Submodule ℂ F} {Hc : D →ₗ[ℂ] F} {A : Dom →ₗ[ℂ] F} (h : IsSelfAdjointExtension Hc A) (x : D) {lam : ℂ} (hx : Hc x = lam • (x : F)) : ∃ hmem : (x : F) ∈ Dom, A ⟨(x : F), hmem⟩ = lam • (x : F)
--
--   Formalization note: Lean 4 identifier `BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector`.

-- Generated from ChapterStoneEigenflow.lean — theorem BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Mathlib
import Definitions.hex_33.hex_5e.Def_ChapterStoneEigenflow
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.EsaClosure
open BookProof.StoneEigenflow


open scoped InnerProductSpace


open BookProof.ChapterUnitaryTransport BookProof.EsaClosure BookProof.FarisLavine
open BookProof.ChapterStoneResolvent BookProof.StoneBridge

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.StoneEigenflow.isSelfAdjointExtension_eigenvector {D Dom : Submodule ℂ F} {Hc : D →ₗ[ℂ] F}
    {A : Dom →ₗ[ℂ] F} (h : IsSelfAdjointExtension Hc A) (x : D) {lam : ℂ}
    (hx : Hc x = lam • (x : F)) :
    ∃ hmem : (x : F) ∈ Dom, A ⟨(x : F), hmem⟩ = lam • (x : F) := by sorry
