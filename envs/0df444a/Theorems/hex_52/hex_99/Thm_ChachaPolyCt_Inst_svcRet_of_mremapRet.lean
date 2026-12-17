-- Prove2me | Theorems.hex_52.hex_99.Thm_ChachaPolyCt_Inst_svcRet_of_mremapRet
-- name    : ChachaPolyCt.Inst.svcRet_of_mremapRet
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:44.042212+00:00
-- url     : https://prove2.me/theorems/52993633-b598-57cb-8f12-9a2bb62c4056
-- title:
--   A normal `mremap` return is a normal system-call return for the caller
-- statement:
--   If `MremapRet s r`, then `SvcRet s (wrapSvcState s r)`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem ChachaPolyCt.Inst.svcRet_of_mremapRet {s r : State} (h : MremapRet s r) :
    SvcRet s (wrapSvcState s r) := by sorry
