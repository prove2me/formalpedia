-- Prove2me | Theorems.hex_d9.hex_1c.Thm_Poly1305BoringsslV2_finishOk_rep
-- name    : Poly1305BoringsslV2.finishOk_rep
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:36:24.798694+00:00
-- url     : https://prove2.me/theorems/d91cf260-b4a7-52e4-99a1-07b20cd5902f
-- title:
--   BoringSSL Poly1305 (18d1ab4f) on AArch64 — from the representation predicate Rep, CRYPTO_poly1305_finish writes RFC 8439's tag
-- statement:
--   `Poly1305BoringsslV2.finishOk Rep`: the exported function `CRYPTO_poly1305_finish` of the AArch64 object code of BoringSSL's `poly1305.cc` at commit `18d1ab4f` (`Poly1305BoringsslV2.boringsslPoly1305Lib`) meets the contract `Poly1305Boringssl.finishSpec Poly1305BoringsslV2.Rep`, with total correctness, under every placement of the library under which it is `Placeable`. For every frame $R$ and every entry state with the stack pointer 16-byte aligned, with `x0 = state` owning 512 bytes $st$ such that `Rep state st key m`, `x1 = mac` owning 16 bytes and the 48 bytes below the stack pointer lent, separately from $R$: execution terminates and returns to the caller with the stack pointer and the callee-saved registers restored, $R$ untouched, the stack frame handed back, some 512 bytes at `state`, and the 16 bytes `Poly1305Boringssl.poly1305Mac m key` (RFC 8439's `poly1305_mac`) at `mac`; it never panics, exits or runs out of memory.
--
--   `Rep` is the representation predicate of the bundle `Poly1305BoringsslV2_Rep`. With `Poly1305BoringsslV2.initOk_rep` and `Poly1305BoringsslV2.updateOk_rep` this gives the mission's goal `Poly1305BoringsslV2.subroutineOk_init_update_finish`.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc lines 247-332 (CRYPTO_poly1305_finish), compiled for AArch64

import Definitions.hex_2c.hex_65.Def_Poly1305BoringsslV2_Rep

namespace Poly1305BoringsslV2

theorem finishOk_rep :
    finishOk Rep := by
  sorry

end Poly1305BoringsslV2
