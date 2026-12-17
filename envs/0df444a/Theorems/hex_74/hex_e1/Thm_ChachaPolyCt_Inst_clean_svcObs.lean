-- Prove2me | Theorems.hex_74.hex_e1.Thm_ChachaPolyCt_Inst_clean_svcObs
-- name    : ChachaPolyCt.Inst.clean_svcObs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:03.702483+00:00
-- url     : https://prove2.me/theorems/74e1c4c3-c5fe-5056-8da3-77ae890c407f
-- title:
--   A system-call observation event is clean
-- statement:
--   For every number `nr` and list `l`, `Clean [.svcObs nr l]`: the constant-time projection keeps the event unchanged.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.clean_svcObs (nr : BitVec 64) (l : List (BitVec 64)) :
    Arm64Ct.Clean [.svcObs nr l] := by sorry
