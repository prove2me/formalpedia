-- Prove2me | Theorems.hex_4f.hex_bd.Thm_GlobalTheory_CompanionTheory_Telescope_telescope_fin_positions
-- name    : GlobalTheory.CompanionTheory.Telescope.telescope_fin_positions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:23:38.607024+00:00
-- url     : https://prove2.me/theorems/4fbd6498-972e-4b5e-95a4-3d85d813e770
-- title:
--   Telescope: telescope fin positions
-- statement:
--   The Telescope construction uses the telescope fin positions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TelescopingCoordinateDifference.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TelescopingCoordinateDifference.lean#L5-L13

import Mathlib
import Definitions.hex_4e.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TelescopingCoordinateDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Telescope

theorem GlobalTheory.CompanionTheory.Telescope.telescope_fin_positions (α : Type) (n : ℕ) (F : (Fin n → α) → ℝ) (a b : Fin n → α) :
    F a - F b = ∑ i : Fin n, (F (fun j => if j < i then b j else a j) - F (fun j => if j ≤ i then b j else a j)) := by sorry
