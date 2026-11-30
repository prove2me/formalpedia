-- Prove2me | Theorems.hex_91.hex_59.Thm_GlobalTheory_T_lu_decomposition_unitriangular_unique
-- name    : GlobalTheory.T.lu_decomposition_unitriangular_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:11.611206+00:00
-- url     : https://prove2.me/theorems/91594f69-f95d-5c92-8fbf-3e4ecf1e0fc9
-- title:
--   T: lu decomposition unitriangular unique
-- statement:
--   The T construction uses the lu decomposition unitriangular unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LuDecompositionUnitriangularUniqueStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LuDecompositionUnitriangularUniqueStatement.lean#L6-L7

import Mathlib
import Definitions.hex_62.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LuDecompositionUnitriangularUnique
import Mathlib
import Definitions.hex_89.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LuDecompositionUnitriangularUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lu_decomposition_unitriangular_unique : ∀ (R : Type) [CommRing R] (m : ℕ) (A₁ A₂ N₁ U N₀ : Matrix (Fin m) (Fin m) R), (∀ i j, i < j → A₁ i j = 0) → (∀ i j, i < j → A₂ i j = 0) → (∀ i j, j < i → N₁ i j = 0) → (∀ i, N₁ i i = 1) → (∀ i j, j < i → U i j = 0) → (∀ i, U i i = 1) → (∀ i j, j < i → N₀ i j = 0) → (∀ i, N₀ i i = 1) → A₁ * A₂ * N₁ = U * N₀ → N₁ = U * N₀ := by sorry
