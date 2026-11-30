-- Prove2me | Theorems.hex_4c.hex_e6.Thm_GlobalTheory_T_nebentypus_slash_oldformLevelRaisingMatrix
-- name    : GlobalTheory.T.nebentypus_slash_oldformLevelRaisingMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:17:58.322378+00:00
-- url     : https://prove2.me/theorems/4ce6a72e-499c-53f5-8b8c-2e51148f30bc
-- title:
--   T: nebentypus slash oldform Level Raising Matrix
-- statement:
--   The T construction uses the nebentypus slash oldform Level Raising Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusSlashOldformLevelRaisingMatrixStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusSlashOldformLevelRaisingMatrixStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusSlashOldformLevelRaisingMatrix
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_a1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusSlashOldformLevelRaisingMatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nebentypus_slash_oldformLevelRaisingMatrix : ∀ (N l : ℕ) (k : ℤ) (a b : ℤ), (l : ℤ) * b - N * a = 1 → ∀ (χ : DirichletCharacter ℂ N) (G : ℍ → ℂ), 0 < l → ChiInv k N (N * l) χ G → ChiInv k N (N * l) χ (G ∣[k] toGL (wOld N l a b)) := by sorry
