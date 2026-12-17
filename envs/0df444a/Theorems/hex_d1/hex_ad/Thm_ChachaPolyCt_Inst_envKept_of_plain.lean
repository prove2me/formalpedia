-- Prove2me | Theorems.hex_d1.hex_ad.Thm_ChachaPolyCt_Inst_envKept_of_plain
-- name    : ChachaPolyCt.Inst.envKept_of_plain
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:48:14.590516+00:00
-- url     : https://prove2.me/theorems/d1adcf35-2bee-5c30-8398-c4bbc58f4854
-- title:
--   A leaf call keeps the environment
-- statement:
--   If `PlainPre sec lo sh s₀` and `PlainPost lo sh s₀ s` (the leaf contract's pre- and postcondition for some secrets, stack bound `lo` and shape `sh`), then `EnvKept s₀ s`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envKept_of_plain {sec : Secrets} {lo : BitVec 64} {sh : PlainShape} {s₀ s : State}
    (hpre : PlainPre sec lo sh s₀) (hpost : PlainPost lo sh s₀ s) : EnvKept s₀ s := by sorry
