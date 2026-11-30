-- Prove2me | Theorems.hex_c2.hex_9d.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_diff_cZ
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.diff_cZ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:53:24.27288+00:00
-- url     : https://prove2.me/theorems/c29d9dc1-819e-5509-ab64-48634f069370
-- title:
--   Alt Pf: diff c Z
-- statement:
--   The Alt Pf construction uses the diff c Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L277-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L277-L291

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {k : Type} [Field k] [Fintype k]

theorem GlobalTheory.CompanionTheory.Jp.AltPf.diff_cZ (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) : Differentiable ℂ (cZ ψ₀ β) := by sorry
