-- Prove2me | Theorems.hex_5f.hex_5b.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_Wz_left
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.Wz_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:53:19.186883+00:00
-- url     : https://prove2.me/theorems/5f5b7be9-6aa2-58ba-9837-79f4dea109c3
-- title:
--   Alt Pf: Wz left
-- statement:
--   The Alt Pf construction uses the Wz left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L258-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L258-L261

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

theorem GlobalTheory.CompanionTheory.Jp.AltPf.Wz_left (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (z : ℂ) (a d : GL (Fin n) k)
    (b : Matrix (Fin n) (Fin n) k) (g : GL (Ix n) k) : Wz ψ₀ β z (pM a d b * g) = Wz ψ₀ β z g := by sorry
