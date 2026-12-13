-- Prove2me | Theorems.hex_d3.hex_22.Thm_ChachaPolyCt_DrvTok_cmd_slotop
-- name    : ChachaPolyCt.DrvTok.cmd_slotop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T16:16:38.703342+00:00
-- url     : https://prove2.me/theorems/d3224f83-afdd-51ba-8075-98a9015ea31c
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M17 step — the driver's commands zero:, free:, aead:, getiv:
-- statement:
--   A step of milestone M17 (`ChachaPolyCt.drvOk_of_families`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the driver's token is constant time from the first instruction of its commands zero:, free:, aead:, getiv: (`0x1002150` in `main`).
--
--   **Statement.** For every kernel `k` satisfying `KernelOk` and every allocator, error-queue and context representation `HInv`, `EInv`, `CInv` meeting the families' contracts (`HeapOk`, `ErrOk`, `OsslOk`, `CtxOk`, the hypotheses of M17), every environment `env`, driver record `p` and admissible entry pair `s` of `DrvOk` (`TokEntry`): if the token begins with `zero:` or `free:` or `aead:` or `getiv:`, then take any pair of states at `0x1002150` in the dispatch's invariant (`DAt p s (slot p)`: `main`'s frame and registers as at the token's entry, memory changed only in the scratch stack and the loop-index slot, `x27` the token's address, the runs low-equivalent). From that pair each run continues, in lockstep with constant-time equivalent traces, to the token's stop `TokStop`: the loop head with the next index, `main`'s epilogue, or the end of the process. It reaches `DrvOk`'s post-state (`TokGoal`): the image is loaded, and for one public result the two final states are low-equivalent for `drvSecOut` and each satisfies `TokPost` from its entry state. In Lean, `Cmd k HInv EInv CInv env p s 0x1002150#64 M`, with the definitions of `Def_ChachaPolyCt_DrvTok`.
--
--   M17 follows from the thirteen statements `ChachaPolyCt.DrvTok.cmd_*` and the proof of `main`'s dispatch (the `strncmp`/`strcmp` chain from the loop head to each command's entry, and the malformed-token exit).
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's code for the command(s) zero:, free:, aead:, getiv:, from 0x1002150 (a step of the proof of ChachaPolyCt.drvOk_of_families)

import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok

open ChachaPolyCt

namespace ChachaPolyCt.DrvTok

theorem cmd_slotop :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry HInv EInv CInv env p s →
          Cmd k HInv EInv CInv env p s 0x1002150#64 (Pre p 5 litZero ∨ Pre p 5 litFree ∨ Pre p 5 litAead ∨ Pre p 6 litGetiv) := by
  sorry

end ChachaPolyCt.DrvTok
