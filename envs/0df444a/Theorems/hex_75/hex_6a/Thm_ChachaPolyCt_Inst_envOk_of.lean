-- Prove2me | Theorems.hex_75.hex_6a.Thm_ChachaPolyCt_Inst_envOk_of
-- name    : ChachaPolyCt.Inst.envOk_of
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:54.002891+00:00
-- url     : https://prove2.me/theorems/756aba5e-cf5a-57a8-a7c3-982b026f89dd
-- title:
--   The call environment survives a change that keeps the thread pointer, the image's permissions and `vmlock`
-- statement:
--   If `EnvOk s`, `s'.tpidrEl0 = s.tpidrEl0`, every address of `InImage` has the same permission and VM metadata in `s'.mem` as in `s.mem`, and every byte of `InVmlock` is the same in both, then `EnvOk s'`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envOk_of {s s' : State} (h : EnvOk s) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hm : ∀ a, InImage a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (hvm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' := by sorry
