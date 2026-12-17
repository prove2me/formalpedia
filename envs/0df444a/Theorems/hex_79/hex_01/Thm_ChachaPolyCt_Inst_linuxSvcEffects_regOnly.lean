-- Prove2me | Theorems.hex_79.hex_01.Thm_ChachaPolyCt_Inst_linuxSvcEffects_regOnly
-- name    : ChachaPolyCt.Inst.linuxSvcEffects_regOnly
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:52:54.822876+00:00
-- url     : https://prove2.me/theorems/7901411f-6089-5334-8081-4f07f4276b43
-- title:
--   The effect of a register-only system call
-- statement:
--   If `s.regs.read 8 = nr`, `RegOnly nr` and `s'.status = .Running`, then `linuxSvcEffects s s' = [.svcObs nr (svcArgs s s' nr)]`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem ChachaPolyCt.Inst.linuxSvcEffects_regOnly (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr)
    (ho : RegOnly nr) (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (svcArgs s s' nr)] := by sorry
