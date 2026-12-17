-- Prove2me | Theorems.hex_99.hex_be.Thm_ChachaPolyCt_Inst_envKept_of_stackWrite
-- name    : ChachaPolyCt.Inst.envKept_of_stackWrite
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:16.805008+00:00
-- url     : https://prove2.me/theorems/99bef9da-0ad9-558e-861e-82789181a2fd
-- title:
--   A stack write before the rest of a call keeps the environment
-- statement:
--   Let `s` be a state, `lo` a stack bound, `m` a memory with `Wrote (stackBelow lo s.sp) s.mem m` where no byte from `lo` up to `s.sp` is in `InImage`, and `r`, `x` a register file and an address. If `EnvKept { s with regs := r, mem := m, pc := x } U`, then `EnvKept s U`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envKept_of_stackWrite {s U : State} {lo : BitVec 64} (r : RegFile) (m : Memory)
    (x : BitVec 64) (w : Arm64Ct.Wrote (stackBelow lo s.sp) s.mem m)
    (hni : ∀ a, stackBelow lo s.sp a → ¬ InImage a)
    (h : EnvKept { s with regs := r, mem := m, pc := x } U) : EnvKept s U := by sorry
