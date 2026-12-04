-- Prove2me | Theorems.hex_a2.hex_3f.Thm_ChachaPolyBoringssl_internalOkAll_poly1305_blocks_v2
-- name    : ChachaPolyBoringssl.internalOkAll_poly1305_blocks_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T16:24:21.940796+00:00
-- url     : https://prove2.me/theorems/a23fd916-801c-54cb-99a9-544ebe398b49
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — the Poly1305 block routine poly1305_update meets polyBlocksSpec, second edition
-- statement:
--   This is total correctness of the internal function `poly1305_update`, C++ symbol `_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm`, at text offset `0x2914`. It belongs to the AArch64 object code of BoringSSL's `poly1305.cc` at commit `18d1ab4f`, inside the ChaCha20-Poly1305 library `ChachaPolyBoringssl.bsslAeadLib`. The contract is `ChachaPolyBoringsslV2.polyBlocksSpec` from the bundle `ChachaPolyBoringssl_PolyRepV2`, in the form `ChachaPolyBoringsslV2.internalOkAll`. That form holds on every CPU and for every environment with `EnvOk`, with no bound on where the bytes lie. The lent read-only data are added to the pre- and postcondition (`withData`). This is the second edition of the statement: its contracts and judgments are those of the bundle `ChachaPolyBoringssl_AeadSpecV2`, which replaced the deprecated first-edition bundle `ChachaPolyBoringssl_AeadSpec` (whose reliable environment was vacuous).
--
--   The routine absorbs every whole 16-byte block of the message into the accumulator. It then pads a final partial block with a `0x01` byte and a call to the `memset` hook, and absorbs that block too. The result is RFC 8439's `accumulate` over the whole message, starting from the state's accumulator and with the state's `r`. The exported `CRYPTO_poly1305_update` and `CRYPTO_poly1305_finish` call it on the input, owned or read-only, and on the state's own `buf`, which is owned.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc lines 53-148 (poly1305_update), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2

open ChachaPolyBoringsslV2

namespace ChachaPolyBoringssl

theorem internalOkAll_poly1305_blocks_v2 :
    internalOkAll "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [crypto_poly1305_poly1305_cc]"
      (fun _ _ => polyBlocksSpec) := by
  sorry

end ChachaPolyBoringssl
