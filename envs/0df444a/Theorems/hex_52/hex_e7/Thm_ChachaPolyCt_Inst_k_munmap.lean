-- Prove2me | Theorems.hex_52.hex_e7.Thm_ChachaPolyCt_Inst_k_munmap
-- name    : ChachaPolyCt.Inst.k_munmap
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:49.702666+00:00
-- url     : https://prove2.me/theorems/52e7f04c-af38-586a-a8ce-a0c7308b26e3
-- title:
--   A deterministic kernel answers `munmap` as the semantics does
-- statement:
--   If `KernelOk k` and `s.regs.read 8 = 215`, then `k s = execMunmap s`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.k_munmap {k : State → State} (hk : Arm64Ct.KernelOk k) (s : State)
    (h8 : s.regs.read 8 = 215#64) : k s = execMunmap s := by sorry
