-- Prove2me | Theorems.hex_79.hex_71.Thm_Q770_exit_run_q807s
-- name    : Q770.exit_run_q807s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T18:44:56.488729+00:00
-- url     : https://prove2.me/theorems/797124da-32de-5426-9d38-f648055b2823
-- title:
--   Q770.exit_run_q807s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk`, carved for this platform from the Lean development *Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q770`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem exit_run_q807s (k : State → State) (hk : KernelOk k) (e : State) (lo : BitVec 64)
--       (he : Entry e) (hpc : e.pc = exitAddr) (hcode : Code e.mem) (hsp0 : e.sp.toNat % 16 = 0)
--       (hroom : lo.toNat + 1024 ≤ e.sp.toNat) (hview : ExitView e)
--       (hstack : ∀ a, stackBelow lo e.sp a → IsRw e.mem a ∧ ¬ ExitBytes a)
--       (code : BitVec 64) (hcodev : code = ((e.regs.read 0).setWidth 32).signExtend 64) :
--       ∃ s' rf ps' m', Run k e e s' (exitTrace e.sp code) ∧
--         s' = (mk e rf (e.sp + 0xffffffffffffffe0#64) 0x100b1e8#64
--           ps' m').setStatus (.Exited code) ∧
--         (∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 19 → i ≠ 29 → i ≠ 30 → rf i = e.regs.read i) ∧
--         rf 19 = ((e.regs.read 0).setWidth 32).setWidth 64 ∧
--         rf 29 = e.sp + 0xffffffffffffffe0#64 ∧ rf 30 = 0x100b1dc#64 ∧
--         Inv (stackBelow lo e.sp) e.mem m'
--   ```
--
--   **Definitions.** The statement is written with `Q770.Code`, `Q770.Entry`, `Q770.Inv`, `Q770.Run`, `Q770.exitTrace` and `Q770.mk` (definitions bundle `Q807S000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.startOk_and_exitOk` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_f2.hex_32.Def_Q807S000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

theorem exit_run_q807s (k : State → State) (hk : KernelOk k) (e : State) (lo : BitVec 64)
    (he : Entry e) (hpc : e.pc = exitAddr) (hcode : Code e.mem) (hsp0 : e.sp.toNat % 16 = 0)
    (hroom : lo.toNat + 1024 ≤ e.sp.toNat) (hview : ExitView e)
    (hstack : ∀ a, stackBelow lo e.sp a → IsRw e.mem a ∧ ¬ ExitBytes a)
    (code : BitVec 64) (hcodev : code = ((e.regs.read 0).setWidth 32).signExtend 64) :
    ∃ s' rf ps' m', Run k e e s' (exitTrace e.sp code) ∧
      s' = (mk e rf (e.sp + 0xffffffffffffffe0#64) 0x100b1e8#64
        ps' m').setStatus (.Exited code) ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 19 → i ≠ 29 → i ≠ 30 → rf i = e.regs.read i) ∧
      rf 19 = ((e.regs.read 0).setWidth 32).setWidth 64 ∧
      rf 29 = e.sp + 0xffffffffffffffe0#64 ∧ rf 30 = 0x100b1dc#64 ∧
      Inv (stackBelow lo e.sp) e.mem m' := by
  sorry

end Q770
end
