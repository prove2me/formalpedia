-- Prove2me | Theorems.hex_76.hex_0c.Thm_GlobalTheory_T_flagLatticeStabiliserRealGroup_mul_mem
-- name    : GlobalTheory.T.flagLatticeStabiliserRealGroup_mul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:38:20.957865+00:00
-- url     : https://prove2.me/theorems/760cc280-0ac1-59c6-ae8a-309c8c638751
-- title:
--   T: flag Lattice Stabiliser Real Group mul mem
-- statement:
--   The T construction uses the flag Lattice Stabiliser Real Group mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagLatticeStabiliserRealGroupMulMemStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagLatticeStabiliserRealGroupMulMemStatement.lean#L6-L7

import Mathlib
import Definitions.hex_75.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLatticeStabiliserRealGroupMulMem
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_39.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLatticeStabiliserRealGroupMulMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flagLatticeStabiliserRealGroup_mul_mem : ∀ (I : AutInst) (xf : I.Gf) (a : ℕ) (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)), ∀ x ∈ flagGroup I xf S, ∀ y ∈ flagGroup I xf S, x * y ∈ flagGroup I xf S := by sorry
