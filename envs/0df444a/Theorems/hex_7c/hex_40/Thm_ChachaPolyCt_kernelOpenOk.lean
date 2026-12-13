-- Prove2me | Theorems.hex_7c.hex_40.Thm_ChachaPolyCt_kernelOpenOk
-- name    : ChachaPolyCt.kernelOpenOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:33:43.193125+00:00
-- url     : https://prove2.me/theorems/7c40ecde-125c-5bc6-8a4d-9c9e946be099
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the open kernel runs in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `KernelOpenOk (kernelProgram k)` (bundle `ChachaPolyCt_Leaf`): `chacha20_poly1305_open(out, in, n, ad, ad_len, data)`, with the six arguments and the return address public (and a return site of the call: one of `returnSites`, with `sp` 16-byte aligned), in place or on disjoint buffers, the 48-byte data block (key, a zero 32-bit counter, the 12-byte nonce) disjoint from every other buffer, less than $2^{38} - 64$ bytes of ciphertext and less than $2^{63}$ bytes of additional data (`KPre`): returns under AAPCS64 with memory changed only in the output, the data block and the stack it uses, and the first 16 bytes of the data block hold RFC 8439's tag (`aeadTag`) over the additional data and the ciphertext under the key and nonce, all as on entry. Key, nonce, ciphertext and additional data may be secret; the output (plaintext) and the data block are secret afterwards. The contract says nothing about the plaintext's value.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl (chacha20_poly1305_open)

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

open ChachaPolyCt

theorem ChachaPolyCt.kernelOpenOk :
    ∀ k, KernelOk k → KernelOpenOk (kernelProgram k) := by
  sorry
