-- Prove2me | Theorems.hex_7d.hex_68.Thm_ChachaPolyCt_Inst_errnoAddr_eq
-- name    : ChachaPolyCt.Inst.errnoAddr_eq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:48:02.035028+00:00
-- url     : https://prove2.me/theorems/7d68ec2a-e6ee-5e75-9534-7f9a87520d03
-- title:
--   The address of `errno` from the thread pointer
-- statement:
--   `tpAddr - 164 = errnoAddr` (as 64-bit words): musl's `__errno_location()` returns the thread pointer minus `0xa4`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.errnoAddr_eq : tpAddr - 164#64 = errnoAddr := by sorry
