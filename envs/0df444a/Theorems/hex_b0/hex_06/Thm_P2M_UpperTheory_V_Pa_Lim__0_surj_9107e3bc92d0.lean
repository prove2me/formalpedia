-- Prove2me | Theorems.hex_b0.hex_06.Thm_P2M_UpperTheory_V_Pa_Lim__0_surj_9107e3bc92d0
-- name    : P2M_UpperTheory_V_Pa_Lim__0_surj_9107e3bc92d0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:19:25.002824+00:00
-- url     : https://prove2.me/theorems/b006745e-6741-4d04-a5b2-99d10afb3a20
-- title:
--   P2 M Upper Theory V Pa Lim  0 surj 9107e3bc92d0: P2 M Upper Theory V Pa Lim  0 surj 9107e3bc92d0
-- statement:
--   The P2 M Upper Theory V Pa Lim  0 surj 9107e3bc92d0 construction uses the P2 M Upper Theory V Pa Lim  0 surj 9107e3bc92d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SecondSelmerSpanBoundAtAllLevels.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SecondSelmerSpanBoundAtAllLevels.lean#L138-L140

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
open UpperTheory.V.Pa.Lim
variable {G0 : Glob l L} {T : TWGrp G0} (Λ : Lim T)

theorem P2M_UpperTheory_V_Pa_Lim__0_surj_9107e3bc92d0 (N : ℕ) : Function.Surjective (Λ.π0 N) := by sorry

alias «UpperTheory».«V».«Pa».«Lim».«π0_surj» := P2M_UpperTheory_V_Pa_Lim__0_surj_9107e3bc92d0
