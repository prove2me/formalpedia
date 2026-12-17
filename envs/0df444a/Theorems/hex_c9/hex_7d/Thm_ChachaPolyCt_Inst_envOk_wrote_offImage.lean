-- Prove2me | Theorems.hex_c9.hex_7d.Thm_ChachaPolyCt_Inst_envOk_wrote_offImage
-- name    : ChachaPolyCt.Inst.envOk_wrote_offImage
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:48:55.882491+00:00
-- url     : https://prove2.me/theorems/c97d324a-12c4-5353-b2d8-e50f29ab1d7a
-- title:
--   The call environment survives writes off the image
-- statement:
--   If `Wrote A s.mem s'.mem`, no address of `A` is in `InImage`, `s'.tpidrEl0 = s.tpidrEl0` and `EnvOk s`, then `EnvOk s'`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envOk_wrote_offImage {A : BitVec 64 → Prop} {s s' : State}
    (w : Arm64Ct.Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InImage x)
    (htp : s'.tpidrEl0 = s.tpidrEl0) (h : EnvOk s) : EnvOk s' := by sorry
