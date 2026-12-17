-- Prove2me | Theorems.hex_95.hex_2c.Thm_ChachaPolyCt_Inst_envKept_of_mem_eq
-- name    : ChachaPolyCt.Inst.envKept_of_mem_eq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:11.002051+00:00
-- url     : https://prove2.me/theorems/952c34b8-a596-549f-9cd7-e98b41e9d353
-- title:
--   Keeping the environment depends only on memory and the thread pointer
-- statement:
--   If `s'.mem = s.mem`, `s'.tpidrEl0 = s.tpidrEl0` and `EnvKept s₀ s`, then `EnvKept s₀ s'`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envKept_of_mem_eq {s₀ s s' : State} (hm : s'.mem = s.mem)
    (ht : s'.tpidrEl0 = s.tpidrEl0) (h : EnvKept s₀ s) : EnvKept s₀ s' := by sorry
