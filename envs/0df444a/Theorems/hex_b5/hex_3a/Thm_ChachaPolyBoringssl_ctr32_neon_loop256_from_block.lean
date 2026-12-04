-- Prove2me | Theorems.hex_b5.hex_3a.Thm_ChachaPolyBoringssl_ctr32_neon_loop256_from_block
-- name    : ChachaPolyBoringssl.ctr32_neon_loop256_from_block
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:21:49.951429+00:00
-- url     : https://prove2.me/theorems/b53a3c14-041f-5d7e-9872-0413744eafb5
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — ChaCha20_ctr32_neon's 256-byte loop entered at any block runs to the return
-- statement:
--   A step of the proof of `ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon`: the code from `.Loop_outer_neon` of `ChaCha20_ctr32_neon` (text offset 22848 of `ChachaPolyBoringssl.bsslAeadLib`, BoringSSL `crypto/chacha/asm/chacha-armv8.pl` at commit `18d1ab4f`) to the function's return, entered at block $j$. It covers the 256-byte loop, the tail `.Ltail_neon` (which may finish in `ChaCha20_ctr32_nohw`'s byte loop) and the epilogues. The function's setup reaches it at block 0; the 512-byte path reaches it when at least 192 bytes remain. The definitions are those of the bundle `ChachaPolyBoringssl_NeonSteps`.
--
--   The setting and the continuation are those of `ChachaPolyBoringssl.ctr32_nohw_loop_from_block`: placement, CPU, frame address $A$, key, nonce, counter, input $x$ at $X_1$ written at $X_0$ (possibly in place), packed registers $P$ with `nhInit r = initState key (ctr + j) nonce` under `PkOk r P j`, and a continuation from the return with the encryption at $X_0$. In addition, fix vectors $R_{24}, R_{25}, R_{26}$ such that any vector registers holding them in `v24`, `v25`, `v26` and `ctrRow nonce c` in a register $d$ hold `initState key c nonce` as the block `neSt v 24 25 26 d`.
--
--   Then, for every block $j$ with $64j < |x|$, the state at text 22848 reaches $Q$ when it has the general registers, stack pointer and memory of `ctr32_nohw_loop_from_block` at block $j$, and vector registers with `v24`–`v26` $= R_{24}, R_{25}, R_{26}$, `v27`, `v28`, `v29` the counter rows `ctrRow nonce (ctr + j + 1)`, `(ctr + j + 2)`, `(ctr + j + 3)`, `v31` the vector with lanes $4, 0, 0, 0$, and the low halves of `v8`–`v15` as in $V$.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/asm/chacha-armv8.pl (ChaCha20_ctr32_neon, the 256-byte loop .Loop_outer_neon, its tail and epilogues), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_a7.hex_65.Def_ChachaPolyBoringssl_NeonSteps

namespace ChachaPolyBoringssl

open Arm64 Arm64.Obj NeonSteps

theorem ctr32_neon_loop256_from_block {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    {s0 : State} {Q : State → Prop} (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (A : BitVec 64) (hA : (A &&& 0b1111#64) = 0#64) (hSP : ((A - 64#64) &&& 0b1111#64) = 0#64)
    (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (X0 X1 : BitVec 64)
    (hn : x.length < 2 ^ 64) (Pv : BitVec 5 → BitVec 64)
    (hinit : ∀ (r : BitVec 5 → BitVec 64) (j : Nat), 64 * j < x.length → PkOk r Pv j →
      nhInit r = initState key (ctr + BitVec.ofNat 32 j) nonce)
    (R24 R25 R26 : BitVec 128)
    (hvinit : ∀ (v : BitVec 5 → BitVec 128) (c : BitVec 32) (d : Nat), d < 32 → v 24#5 = R24 →
      v 25#5 = R25 → v 26#5 = R26 → v (BitVec.ofNat 5 d) = ctrRow nonce c →
      neSt v 24 25 26 d = initState key c nonce)
    (ip : Bool) (G Wr : SepProp) (s : BitVec 5 → BitVec 64)
    (hrd : ∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
      (m' ⊨ ((X0 + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = x.drop k) →
      Readable m' (X1 + BitVec.ofNat 64 k) (x.drop k))
    (V : BitVec 5 → BitVec 128)
    (Kf : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      (∀ i, 19 ≤ i → i ≤ 30 → r' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) → VKeep v' V →
      (m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      Reach cpu (bsslAeadLib.program pl ex) (mkS s0 (s 30#5) r' (A + 96#64) ps' m' v') Q) :
    ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
      (y : List (BitVec 8)),
      64 * j < x.length →
      r 0#5 = X0 + BitVec.ofNat 64 (64 * j) → r 1#5 = X1 + BitVec.ofNat 64 (64 * j) →
      r 2#5 = BitVec.ofNat 64 (x.length - 64 * j) → PkOk r Pv j → r 29#5 = A →
      y.length = x.length - 64 * j → (ip = true → y = x.drop (64 * j)) →
      v 24#5 = R24 → v 25#5 = R25 → v 26#5 = R26 →
      v 27#5 = ctrRow nonce (ctr + BitVec.ofNat 32 (j + 1)) →
      v 28#5 = ctrRow nonce (ctr + BitVec.ofNat 32 (j + 2)) →
      v 29#5 = ctrRow nonce (ctr + BitVec.ofNat 32 (j + 3)) →
      v 31#5 = ofLanes 4#32 0#32 0#32 0#32 → VKeep v V →
      (m ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce (x.take (64 * j))) ∗
        ((X0 + BitVec.ofNat 64 (64 * j)) ↦ₛ y) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      (bsslAeadLib.program pl ex).CodeLoaded m →
      Reach cpu (bsslAeadLib.program pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22848) r (A - 64#64) ps m v) Q := by
  sorry

end ChachaPolyBoringssl
