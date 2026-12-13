-- Prove2me | Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk
-- name    : ChachaPolyCt.memOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:30:07.380372+00:00
-- url     : https://prove2.me/theorems/d2ecb0ec-9111-5afd-9b95-db5d4d4d2b00
-- title:
--   musl string functions — memcpy, memmove, memset, strcmp and strncmp run in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `MemOk (kernelProgram k)` (bundle `ChachaPolyCt_Leaf`): five leaf contracts, each with its argument registers and return address public (and a return site of the call: one of `returnSites`, with `sp` 16-byte aligned) and an AAPCS64 return, memory changed only in the destination and the stack used.
--   - `memcpy(dst, src, n)` on disjoint buffers and `memmove(dst, src, n)` on any, with $n \le 2^{63}$ (its overlap test computes `src - dst - n` against `-2n` modulo $2^{64}$, so a larger `n` can take the forward copy on overlapping buffers): return `dst`, and the destination holds the source's entry bytes; each destination byte is secret exactly when its source byte was.
--   - `memset(dst, c, n)`: returns `dst`, fills with `c`; the bytes are public afterwards.
--   - `strcmp(a, b)` and `strncmp(a, b, n)` on public C strings: the result is zero exactly when the strings (for `strncmp`, their first `n` bytes counting the terminator) are equal, and it is public.
--
--   Copied bytes may be secret; every buffer is shorter than $2^{64}$ bytes.
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), src/string (memcpy, memmove, memset, strcmp, strncmp)

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

open ChachaPolyCt

theorem ChachaPolyCt.memOk :
    ∀ k, KernelOk k → MemOk (kernelProgram k) := by
  sorry
