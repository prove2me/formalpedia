-- Prove2me | Theorems.hex_d4.hex_c9.Thm_ChachaPolyCt_Inst_osslHookBytes_image
-- name    : ChachaPolyCt.Inst.osslHookBytes_image
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:46:29.119482+00:00
-- url     : https://prove2.me/theorems/d4c971f8-d8b7-5cf1-a387-bac589a7f145
-- title:
--   The bytes of the OpenSSL hook bytes lie in the executable's image
-- statement:
--   For every address `a`, if `OsslHookBytes a` then `InImage a` (the image is `[0x1000000, 0x1012000)`).
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.osslHookBytes_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by sorry
