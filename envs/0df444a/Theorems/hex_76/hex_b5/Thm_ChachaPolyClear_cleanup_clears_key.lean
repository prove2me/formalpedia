-- Prove2me | Theorems.hex_76.hex_b5.Thm_ChachaPolyClear_cleanup_clears_key
-- name    : ChachaPolyClear.cleanup_clears_key
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-17T15:57:53.804522+00:00
-- url     : https://prove2.me/theorems/76b54cc4-699d-5d10-9f57-11eca6b81e99
-- title:
--   ChaCha20-Poly1305 EVP_AEAD_CTX_cleanup leaves no trace of the key in memory (false: the key stays in the context)
-- statement:
--   One call of BoringSSL's `EVP_AEAD_CTX_cleanup(ctx)` on a ChaCha20-Poly1305 context leaves nothing in memory that depends on the context's key.
--
--   Take two calls entered in the same way: the same memory and the same registers, except that the two contexts hold different 32-byte keys. When both return, their memories agree at every byte, the context object included.
--
--   The code is the executable `ChachaPolyCt.scriptElf` (BoringSSL at commit 18d1ab4f with musl 1.2.5, statically linked for AArch64), run on the semantics `Arm64.Program.linux`.
--
--   *Formalization note.* The calls are entered as the executable's callers enter them (`CallEntry`):
--   - the image is loaded;
--   - the stack pointer is 16-byte aligned, with 4096 bytes of read-write stack below it;
--   - the return address is one of the executable's call sites of `EVP_AEAD_CTX_cleanup`.
--
--   The 576-byte context object is read-write, below $2^{48}$, off the image and off that stack (`ObjOk`), and it holds a ChaCha20-Poly1305 context as `EVP_AEAD_CTX_init` leaves it (`ChachaCtxAt`): its method pointer is `EVP_aead_chacha20_poly1305()`'s, and its first 32 state bytes are the key.
--
--   The two entry states agree everywhere except at the key bytes (`LowEq (Secrets.memOnly (CtxKey ctx))`). The conclusion (`Cleared`) compares all of memory, permissions, `sp`, `pc`, the general registers `x19`–`x30` and the low halves of `v8`–`v15`. Caller-saved registers and the flags are out of scope.
--
--   *Status.* This statement is false, and it is published with its disproof. `EVP_AEAD_CTX_cleanup` (`crypto/fipsmodule/cipher/aead.cc.inc`) calls the AEAD's cleanup hook, which is empty for ChaCha20-Poly1305 (`crypto/cipher/e_chacha20poly1305.cc`), and only clears `ctx->aead`. The key stays in bytes 8–39 of the context after the call. A context freed by `EVP_AEAD_CTX_free` is wiped by `OPENSSL_free`, but one on the stack or inside another object keeps the key. BoringSSL's header `aead.h` does not promise a wipe here: the statement asks for a hardening property, not a documented one.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), linked with musl 1.2.5 into the AArch64 executable ChachaPolyCt.scriptElf, crypto/fipsmodule/cipher/aead.cc.inc, EVP_AEAD_CTX_cleanup on a ChaCha20-Poly1305 context: secret clearing of the key (false; disproved)

import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call

open Arm64 ChachaPolyCt ChachaPolyClear

theorem ChachaPolyClear.cleanup_clears_key :
    ∀ (s₁ s₂ : State) (k₁ k₂ : List (BitVec 8)),
      CallEntry cleanupAddr 4096 s₁ → CallEntry cleanupAddr 4096 s₂ →
      ObjOk (s₁.regs.read 0) 576 4096 s₁ → ObjOk (s₂.regs.read 0) 576 4096 s₂ →
      ChachaCtxAt (s₁.regs.read 0) k₁ s₁ → ChachaCtxAt (s₂.regs.read 0) k₂ s₂ →
      Arm64Ct.LowEq (Secrets.memOnly (CtxKey (s₁.regs.read 0))) s₁ s₂ →
      ∀ s₁' s₂' tr₁ tr₂,
        Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₁) s₁ s₁' tr₁ →
        Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₂) s₂ s₂' tr₂ →
        Cleared s₁' s₂' := by
  sorry
