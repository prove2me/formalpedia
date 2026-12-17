-- Prove2me | Theorems.hex_af.hex_4c.Thm_ChachaPolyCt_Inst_vmlock_frozenStatic
-- name    : ChachaPolyCt.Inst.vmlock_frozenStatic
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:45:53.248581+00:00
-- url     : https://prove2.me/theorems/af4c6aa6-ca08-5fe3-8744-938a97e61300
-- title:
--   The bytes of `vmlock` are frozen static data
-- statement:
--   For every address `a`, if `InVmlock a` then `FrozenStatic a`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.vmlock_frozenStatic {a : BitVec 64} (h : InVmlock a) : FrozenStatic a := by sorry
