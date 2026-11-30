-- Prove2me | Theorems.hex_c2.hex_c5.Thm_UpperTheory_GL_rec_surj
-- name    : UpperTheory.GL.rec_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:14:30.426458+00:00
-- url     : https://prove2.me/theorems/c2c512a6-8b7c-46e9-a1b5-8cd5e984503f
-- title:
--   GL: rec surj
-- statement:
--   The GL construction uses the rec surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ConductorsKronecker/RecSurj.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ConductorsKronecker/RecSurj.lean#L6-L17

import Definitions.hex_47.hex_20.Def_Development_AutomorphicArithmetic_PrimitiveCosets_RecH
import Definitions.hex_c7.hex_f0.Def_Development_AutomorphicArithmetic_PrimitiveCosets_ToEBij
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Comparison₂ Formalism Formalism.HC Formalism.D5 Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.LHost NumberField Ideal

theorem UpperTheory.GL.rec_surj :
    ∀ {φ : Frame} (H : HostAx φ), Function.Surjective (recH H.toHostRaw) ∧ Function.Injective (dirChar (recH H.toHostRaw)) := by sorry
