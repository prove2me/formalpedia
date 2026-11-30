-- Prove2me | Theorems.hex_93.hex_b8.Thm_P2M_UpperTheory_V_Pa_TWQuot_comm__09aec2402b8c
-- name    : P2M_UpperTheory_V_Pa_TWQuot_comm__09aec2402b8c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:55:31.789904+00:00
-- url     : https://prove2.me/theorems/93b8b32a-a35d-44fc-8cf3-b6fca2d319b3
-- title:
--   P2 M Upper Theory V Pa TWQuot comm  09aec2402b8c: P2 M Upper Theory V Pa TWQuot comm  09aec2402b8c
-- statement:
--   The P2 M Upper Theory V Pa TWQuot comm  09aec2402b8c construction uses the P2 M Upper Theory V Pa TWQuot comm  09aec2402b8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SecondSelmerSpanBoundAtAllLevels.lean#L268-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SecondSelmerSpanBoundAtAllLevels.lean#L268-L269

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs
import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {l : ℕ} [Fact l.Prime] {L : Loc}
open UpperTheory.V.Pa.TWQuot
variable {G0 : Glob l L} {T : TWGrp G0} (Q : TWQuot T)

theorem P2M_UpperTheory_V_Pa_TWQuot_comm__09aec2402b8c (N : ℕ) (a : (T.GN N).G₀) : (Q.h' N).p₀ ((Q.gN N).p₀ a) = Q.g0.p₀ ((T.h N).p₀ a) := by sorry

alias «UpperTheory».«V».«Pa».«TWQuot».«comm₀» := P2M_UpperTheory_V_Pa_TWQuot_comm__09aec2402b8c
