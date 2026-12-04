-- Prove2me | Theorems.hex_b4.hex_02.Thm_ChachaPolyBoringssl_internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2
-- name    : ChachaPolyBoringssl.internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T18:38:44.659265+00:00
-- url     : https://prove2.me/theorems/b4029eed-ad50-56cc-b6a9-2b5f66f23c58
-- title:
--   e_chacha20poly1305.cc, aead_xchacha20_poly1305_openv_detached — the method contract with the nonce and AAD read from one owned run after the output, the library state anywhere
-- statement:
--   A strengthening of the second conjunct of `ChachaPolyBoringssl.internalOk_aead_xchacha20_poly1305_sealv_openv_detached_v2` (contract `xOpenvSpec`, bundle `ChachaPolyBoringssl_AeadSpecV2`) for the method `aead_xchacha20_poly1305_openv_detached(ctx, iovecs, nonce, in_tag, aadvecs)` of `crypto/cipher/e_chacha20poly1305.cc` (symbol `xOpenvSym`), with the library-state representation `repC` and a stack frame of `fr "aead_xchacha20_poly1305_openv_detached"` bytes. The ghost is `xOpenvSpec`'s ghost `(c, key, tl, roC, g)` (the context bytes `c` initialised for XChaCha20-Poly1305 with `key` and tag length `tl`) together with a flag `tb` (the received tag is part of the run) and the extra bytes `eb` (the rest of the run). The precondition, the postcondition and the out-of-memory condition are `xOpenvSpec`'s, with three changes.
--
--   - **Where the nonce and the AAD may lie.** With one iovec `v` and one AAD chunk (`VecG.InsideShape`), a nonce or AAD chunk placed `inside` must lie, byte by byte, in the single region `[(v.out, |v.o| + t + |eb|)]` (with `t = |tagBuf|` when `tb` holds and `0` otherwise), holding there the entry memory's bytes (`ReadInside`). This is one run of caller-owned memory: the iovec's output, then, when `tb` holds, the received tag (owned, `roT = false`, at `in_tag = v.out + |v.o|`), then the `|eb|` extra bytes `eb`, owned (`↦ₛ`) at `v.out + |v.o| + t` and handed back unchanged. `xOpenvSpec` admits only the iovec's output. Without exactly one iovec the regions are `outRegions g.vs` and the extra bytes are owned at address `0`.
--   - **Where the library state may lie.** The judgment is `internalOkAll` (no bound on addresses), and the precondition puts `UserSpace.within` (every owned or read byte below $2^{48}$) on everything except the library state `libState repC env q`, which may lie anywhere.
--   - **The lent data.** Since `internalOkAll` does not bound the library's read-only data objects and weak GOT slots (`roData`, `weakGot`, lent to every call), and the function calls the assembly kernel `chacha20_poly1305_open`, whose contract is `internalOk`, the pure part of the precondition also states that each non-empty read-only data object and the two 8-byte GOT slots `OPENSSL_memory_alloc`, `OPENSSL_memory_free` lie below $2^{48}$ (`UserSpace.Range`).
--
--   With `(tb, eb) = (false, [])` the inside regions are `outRegions g.vs` and the extra cell is empty; under the original statement's `UserSpace.within`, which covers the lent data, the range facts hold, so this statement implies the original one.
--
--   Why it is needed. `EVP_AEAD_CTX_open` (`ctxOpenSpec`) admits the nonce and the AD anywhere in its output region, which is longer than the `in_len - tl` bytes of the one iovec it passes: in place the received tag follows the iovec's output there, then the rest of the region; separately the rest of the region follows the output directly. Both are one owned run starting at the iovec's output, as here. `EVP_AEAD_CTX_openv` copies more than 16 iovecs into an `OPENSSL_malloc` block before it calls the method, and `OPENSSL_malloc`'s contract (`opensslMallocSpec`) hands the library state back with no address bound. The method derives the subkey with HChaCha20 from the nonce and calls `chacha20_poly1305_openv_detached`, which reads the nonce and the AAD before writing any output; nothing outside the outputs and the stack is written, so the tag and the extra bytes are read as they are on entry.
--
--   This narrows `ChachaPolyBoringssl.internalOkAll_aead_xchacha20_poly1305_openv_detached_readExtra_v2`, which admits the nonce and AAD in the output, the tag (possibly read-only) and arbitrary extra regions: an AD straddling owned output and a read-only tag cannot be passed to the kernel, whose contract (`kernelOpenSpec`) takes the AD either with one permission for all of it or inside its own output region.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc, aead_xchacha20_poly1305_openv_detached; strengthening of the second conjunct of ChachaPolyBoringssl.internalOk_aead_xchacha20_poly1305_sealv_openv_detached_v2 (bundle ChachaPolyBoringssl_AeadSpecV2)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2 Arm64 Arm64.Obj

theorem ChachaPolyBoringssl.internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2 :
    internalOkAll xOpenvSym (fun (_cpu : V2.Cpu) (env : LibEnv) =>
      Spec.allowOomWhen
      { pre := fun (((c, key, tl, roC, g), (tb, eb)) :
            (List (BitVec 8) × List (BitVec 8) × Nat × Bool × VecG) × Bool × List (BitVec 8)) s0 =>
          let t := if tb then g.tagBuf.length else 0
          let rs := match g.vs with
            | [v] => [(v.out, v.o.length + t + eb.length)]
            | _ => outRegions g.vs
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          UserSpace.within (
            ⌜CtxOk env.pl .xchacha key tl c ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
              (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
              (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
              (tb = true → g.roT = false ∧
                ∃ v, g.vs = [v] ∧ s0.readReg64 .x5 = v.out + BitVec.ofNat 64 v.o.length) ∧
              (∀ d ∈ lib.data, d.readOnly = true → 0 < (lib.patchedData env.pl d).length →
                UserSpace.Range (env.pl.ρ d.sym) (lib.patchedData env.pl d).length) ∧
              UserSpace.Range (env.pl.ρ "OPENSSL_memory_alloc") 8 ∧
              UserSpace.Range (env.pl.ρ "OPENSSL_memory_free") 8⌝ ∗
            bytesIn roC (s0.readReg64 .x0) c ∗
            (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
              arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
            iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
            bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
            frame s0 (fr "aead_xchacha20_poly1305_openv_detached")) ∗
          libState repC env g.q
        post := fun ((c, key, tl, roC, g), (tb, eb)) s0 sf =>
          let t := if tb then g.tagBuf.length else 0
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          let ct := inputs g.vs
          let pt := Kind.stream .xchacha key g.nonce ct
          let tag := Kind.tag .xchacha key g.nonce (aadOf g.as) ct
          bytesIn roC (s0.readReg64 .x0) c ∗
          (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
          frame s0 (fr "aead_xchacha20_poly1305_openv_detached") ∗
          match openErr .xchacha tl g.nonce.length g.tagBuf.length ct.length with
          | some e =>
            ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (g.vs.map (·.o)) ∗ libPushed repC env g.q e
          | none =>
            iovecsPost g.vs (cutLike g.vs pt) ∗
              if tag.take tl = g.tagBuf then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ libState repC env g.q
              else ⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed repC env g.q eBadDecrypt }
      (fun ((_, key, tl, _, g), _) _ _ => g.q = none ∧ xOpenvFails key tl g)) := by
  sorry
