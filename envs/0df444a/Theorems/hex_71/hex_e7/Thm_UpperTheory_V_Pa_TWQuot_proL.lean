-- Prove2me | Theorems.hex_71.hex_e7.Thm_UpperTheory_V_Pa_TWQuot_proL
-- name    : UpperTheory.V.Pa.TWQuot.proL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:32:34.303902+00:00
-- url     : https://prove2.me/theorems/71e7c776-da49-4c59-94e2-9eacbba941b8
-- title:
--   TWQuot: pro L
-- statement:
--   The TWQuot construction uses the pro L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SecondSelmerSpanBoundAtAllLevels.lean#L309-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SecondSelmerSpanBoundAtAllLevels.lean#L309-L309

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

theorem UpperTheory.V.Pa.TWQuot.proL : Q.grp.ProL := by sorry
