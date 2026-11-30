-- Prove2me | Theorems.hex_ae.hex_75.Thm_GlobalTheory_T_isCompact_preimage_mul_star_anisotropic_submodule
-- name    : GlobalTheory.T.isCompact_preimage_mul_star_anisotropic_submodule
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T20:47:58.250576+00:00
-- url     : https://prove2.me/theorems/ae75be24-9cf8-41bb-b2f6-283942c961df
-- title:
--   T: is Compact preimage mul star anisotropic submodule
-- statement:
--   The T construction uses the is Compact preimage mul star anisotropic submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactPreimageMulStarAnisotropicSubmoduleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactPreimageMulStarAnisotropicSubmoduleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactPreimageMulStarAnisotropicSubmodule
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_b6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactPreimageMulStarAnisotropicSubmoduleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompact_preimage_mul_star_anisotropic_submodule : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (r : ℕ) (V : Submodule E (Matrix (Fin r) (Fin r) E)), (∀ z ∈ V, z * star z = 0 → z = 0) → ∀ B : Set (Matrix (Fin r) (Fin r) E), IsCompact B → IsCompact {z : Matrix (Fin r) (Fin r) E | z ∈ V ∧ z * star z ∈ B} := by sorry
