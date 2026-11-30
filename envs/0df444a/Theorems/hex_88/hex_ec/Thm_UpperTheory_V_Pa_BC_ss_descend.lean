-- Prove2me | Theorems.hex_88.hex_ec.Thm_UpperTheory_V_Pa_BC_ss_descend
-- name    : UpperTheory.V.Pa.BC.ss_descend
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:32:09.128114+00:00
-- url     : https://prove2.me/theorems/88ec9334-4d63-52d8-be80-97c807650072
-- title:
--   BC: ss descend
-- statement:
--   The BC construction uses the ss descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/SsDescend.lean#L29-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/SsDescend.lean#L29-L100

import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
import Definitions.hex_25.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_SsDescend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct

theorem UpperTheory.V.Pa.BC.ss_descend :
    ∀ (κ κ' E : Type) [Field κ] [Field κ'] [Algebra κ κ'] [Ring E] [Algebra κ E] [Module.Finite κ E], IsSemisimpleRing (κ' ⊗[κ] E) → IsSemisimpleRing E := by sorry
