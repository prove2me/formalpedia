-- Prove2me | Theorems.hex_50.hex_e8.Thm_GlobalTheory_T_siegelUnitInTower_ne_zero
-- name    : GlobalTheory.T.siegelUnitInTower_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:52:50.814053+00:00
-- url     : https://prove2.me/theorems/50e8ba55-e8d3-40a4-a11b-89ff5ccefc9d
-- title:
--   T: siegel Unit In Tower ne zero
-- statement:
--   The T construction uses the siegel Unit In Tower ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerNeZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerNeZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_43.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZero
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_3d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegelUnitInTower_ne_zero : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Tower Ω ε) (c : ℕ) (x : Fin 2 → ℚ), admitted c x → siegel T c x ≠ 0 := by sorry
