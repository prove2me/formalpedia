-- Prove2me | Theorems.hex_9c.hex_20.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_exists_finset_sep_d2cc3d4e766f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_exists_finset_sep_d2cc3d4e766f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:58:16.970074+00:00
-- url     : https://prove2.me/theorems/9c20e0b5-3786-5eaa-826a-70c770dd3a5f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part exists finset sep d2cc3d4e766f: P2 M Global Theory Companion Theory Hypotheses  Levi Part exists finset sep d2cc3d4e766f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part exists finset sep d2cc3d4e766f construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part exists finset sep d2cc3d4e766f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDimensionalOfSlices.lean#L60-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDimensionalOfSlices.lean#L60-L77

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_exists_finset_sep_d2cc3d4e766f {X : Type} (A : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ A] :
    ∃ S : Finset X, ∀ f ∈ A, (∀ x ∈ S, f x = 0) → f = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«exists_finset_sep» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_exists_finset_sep_d2cc3d4e766f
