-- Prove2me | Theorems.hex_7a.hex_e4.Thm_GlobalTheory_T_section_orthogonal_kernel
-- name    : GlobalTheory.T.section_orthogonal_kernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:36:57.295894+00:00
-- url     : https://prove2.me/theorems/7ae462a8-56e4-5237-b3b0-6697c49dc998
-- title:
--   T: section orthogonal kernel
-- statement:
--   The T construction uses the section orthogonal kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionOrthogonalKernelStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionOrthogonalKernelStatement.lean#L6-L10

import Mathlib
import Definitions.hex_5a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionOrthogonalKernel
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_0a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionOrthogonalKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.section_orthogonal_kernel : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V), KStable M.act N →
    ∀ (B : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ) (k : ℕ) (Ψ : (Fin (k + 1) → NC R S) → N),
    Ψ ∈ ((filt M.act N k).comap (phiN M.act N (k + 1))).orthogonalBilin (formT (k + 1) B) →
    ∀ i g, section1 Ψ i g ∈ (LinearMap.ker (phiN M.act N 1)).orthogonalBilin (formT 1 B) := by sorry
