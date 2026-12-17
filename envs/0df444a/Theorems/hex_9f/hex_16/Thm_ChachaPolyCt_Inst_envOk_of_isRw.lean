-- Prove2me | Theorems.hex_9f.hex_16.Thm_ChachaPolyCt_Inst_envOk_of_isRw
-- name    : ChachaPolyCt.Inst.envOk_of_isRw
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:23.23449+00:00
-- url     : https://prove2.me/theorems/9f169ff8-8628-5079-aa5b-41f67a31b0f7
-- title:
--   The call environment survives a change that keeps the writable segments readable-writable
-- statement:
--   If `EnvOk s`, `s'.tpidrEl0 = s.tpidrEl0`, every address of `InWritableImage` that is `IsRw` in `s.mem` is `IsRw` in `s'.mem`, and every byte of `InVmlock` is the same in both, then `EnvOk s'`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envOk_of_isRw {s s' : State} (h : EnvOk s) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hrw : ∀ a, InWritableImage a → IsRw s.mem a → IsRw s'.mem a)
    (hvm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' := by sorry
