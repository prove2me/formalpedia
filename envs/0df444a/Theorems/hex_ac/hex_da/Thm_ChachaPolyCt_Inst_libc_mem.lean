-- Prove2me | Theorems.hex_ac.hex_da.Thm_ChachaPolyCt_Inst_libc_mem
-- name    : ChachaPolyCt.Inst.libc_mem
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:47.356582+00:00
-- url     : https://prove2.me/theorems/acda2382-b91e-5bad-a6a5-f4318344d281
-- title:
--   Offsets inside musl's `libc` structure
-- statement:
--   For all natural numbers `x` and `j` with `x + j < 0x68`, the address `libcAddr + x + j` (the offsets as 64-bit words) is among the `0x68` bytes from `libcAddr`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.libc_mem (x j : Nat) (h : x + j < 0x68) :
    InRange libcAddr 0x68 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := by sorry
