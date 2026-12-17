-- Prove2me | Theorems.hex_83.hex_ab.Thm_ChachaPolyCt_Inst_isRw_of_perm_vmMeta
-- name    : ChachaPolyCt.Inst.isRw_of_perm_vmMeta
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:29.946506+00:00
-- url     : https://prove2.me/theorems/83ab89f3-7f71-52a7-86e3-04253a561eb7
-- title:
--   Readable-writable bytes depend only on permission and VM metadata
-- statement:
--   If `IsRw m a`, `m'.perm a = m.perm a` and `m'.vmMeta a = m.vmMeta a`, then `IsRw m' a`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.isRw_of_perm_vmMeta {m m' : Memory} {a : BitVec 64} (hm : IsRw m a)
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) : IsRw m' a := by sorry
