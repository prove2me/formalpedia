-- Prove2me | Theorems.hex_ae.hex_ec.Thm_ChachaPolyCt_Inst_imageLoaded_of_mem_eq
-- name    : ChachaPolyCt.Inst.imageLoaded_of_mem_eq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:42.328478+00:00
-- url     : https://prove2.me/theorems/aeeca9d5-23e3-5529-aa19-9eb0d1747034
-- title:
--   A loaded image depends only on memory
-- statement:
--   If `s'.mem = s.mem` and `ImageLoaded s`, then `ImageLoaded s'`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.imageLoaded_of_mem_eq {s s' : State} (h : s'.mem = s.mem) (hl : ImageLoaded s) :
    ImageLoaded s' := by sorry
