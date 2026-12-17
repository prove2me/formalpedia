-- Prove2me | Theorems.hex_51.hex_3e.Thm_ChachaPolyCt_Inst_svcRet_of_kRet
-- name    : ChachaPolyCt.Inst.svcRet_of_kRet
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:52:11.84348+00:00
-- url     : https://prove2.me/theorems/513eb516-7adf-5ba7-96f6-4e057502d773
-- title:
--   A normal kernel return is a normal system-call return for the caller
-- statement:
--   If `KRet s r`, then `SvcRet s (wrapSvcState s r)`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem ChachaPolyCt.Inst.svcRet_of_kRet {s r : State} (h : KRet s r) : SvcRet s (wrapSvcState s r) := by sorry
