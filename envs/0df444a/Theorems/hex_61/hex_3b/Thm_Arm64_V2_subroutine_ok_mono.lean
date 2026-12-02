-- Prove2me | Theorems.hex_61.hex_3b.Thm_Arm64_V2_subroutine_ok_mono
-- name    : Arm64.V2.subroutine_ok_mono
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:45:26.795203+00:00
-- url     : https://prove2.me/theorems/613be0c6-9a9c-5ab3-8fb7-15a3ac18d1c3
-- title:
--   Arm64 semantics v2 — a subroutine contract stays true for a larger extension and a more capable CPU
-- statement:
--   Monotonicity of v2's total-correctness subroutine triple `Arm64.V2.subroutine_ok`: for instruction-set extensions $E$, $E'$ (`Arm64.V2.Ext`) with `E.Extends E'` ($E'$ decodes every word $E$ decodes, needing the same capability bits and executing the same way), and CPUs `cpu`, `cpu'` (`Arm64.V2.Cpu`) such that `cpu'` reports every capability bit `cpu` reports (`cpu.has b = true → cpu'.has b = true` for every bit $b$) and has the same `MIDR_EL1` (`cpu'.midr = cpu.midr`), every triple `subroutine_ok E cpu prog entry spec` implies `subroutine_ok E' cpu' prog entry spec`, for every program $prog$, entry address $entry$ and contract $spec$.
--   $$E \sqsubseteq E' \wedge cpu \le cpu' \wedge \mathrm{subroutine\_ok}(E, cpu, prog, entry, spec) \implies \mathrm{subroutine\_ok}(E', cpu', prog, entry, spec)$$
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), transfer theorem: Arm64.V2.subroutine_ok is monotone in the extension and in the CPU, proved in https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/V2Proofs/Transfer.lean

import Definitions.hex_94.hex_f0.Def_Arm64V2_Hoare

namespace Arm64.V2

theorem subroutine_ok_mono {E E' : Ext} (hE : E.Extends E') {cpu cpu' : Cpu}
    (hle : (∀ b, cpu.has b = true → cpu'.has b = true) ∧ cpu'.midr = cpu.midr) {α : Type}
    {prog : Program} {entry : BitVec 64} {spec : Spec α}
    (h : subroutine_ok E cpu prog entry spec) : subroutine_ok E' cpu' prog entry spec := by
  sorry

end Arm64.V2
