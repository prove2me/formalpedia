-- Prove2me | Theorems.hex_94.hex_fe.Thm_Arm64_V2_subroutine_ok_of_v1_full
-- name    : Arm64.V2.subroutine_ok_of_v1_full
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:45:26.652202+00:00
-- url     : https://prove2.me/theorems/94fe92eb-8b3e-5628-993c-e6ae075b8faa
-- title:
--   Arm64 semantics v2 — a v1 subroutine contract holds in v2 on a CPU reporting every capability
-- statement:
--   Semantics v2 is a conservative extension of DeepMind's AArch64 model (v1, `Arm64.Trusted`): for every instruction-set extension $E$ (`Arm64.V2.Ext`), every `MIDR_EL1` value $m$, program $prog$, entry address $entry$ and contract $spec$, if v1's total-correctness subroutine triple `Arm64.subroutine_ok prog entry spec` holds, then so does v2's `Arm64.V2.subroutine_ok E (Arm64.V2.Cpu.full m) prog entry spec` on the CPU `Cpu.full m`, which reports every `AT_HWCAP` and `AT_HWCAP2` bit and has `MIDR_EL1 = m`. So a proof about code on v1 carries over to v2 unchanged, on a CPU with every capability. `Arm64.V2.subroutine_ok_mono` moves a v2 triple to more capable CPUs and larger extensions.
--   $$\mathrm{subroutine\_ok}_{v1}(prog, entry, spec) \implies \mathrm{subroutine\_ok}_{v2}(E, \mathrm{Cpu.full}(m), prog, entry, spec)$$
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), transfer theorem: a v1 Arm64.subroutine_ok holds in v2 on Cpu.full for every extension, proved in https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/V2Proofs/Transfer.lean

import Definitions.hex_94.hex_f0.Def_Arm64V2_Hoare

namespace Arm64.V2

theorem subroutine_ok_of_v1_full {E : Ext} (m : BitVec 64) {α : Type} {prog : Program}
    {entry : BitVec 64} {spec : Spec α} (h : Arm64.subroutine_ok prog entry spec) :
    subroutine_ok E (Cpu.full m) prog entry spec := by
  sorry

end Arm64.V2
