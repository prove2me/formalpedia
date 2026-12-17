-- Prove2me | Theorems.hex_b4.hex_5c.Thm_ChachaPolyCt_Inst_k_mmap
-- name    : ChachaPolyCt.Inst.k_mmap
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:52:00.43347+00:00
-- url     : https://prove2.me/theorems/b45ca0a0-a7cd-573c-8784-9d93554add63
-- title:
--   A deterministic kernel answers `mmap` as the semantics allows
-- statement:
--   If `KernelOk k` and `s.regs.read 8 = 222`, then `execMmapRel s (k s)`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.k_mmap {k : State → State} (hk : Arm64Ct.KernelOk k) (s : State)
    (h8 : s.regs.read 8 = 222#64) : execMmapRel s (k s) := by sorry
