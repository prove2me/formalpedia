-- Prove2me | Theorems.hex_ad.hex_22.Thm_AesGcmDebianCt_reaches_ret_aes_v8_ctr32_encrypt_blocks_unroll12_eor3
-- name    : AesGcmDebianCt.reaches_ret_aes_v8_ctr32_encrypt_blocks_unroll12_eor3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T02:45:32.833699+00:00
-- url     : https://prove2.me/theorems/ad2240d8-bc73-5a2f-88b6-bcf63e78b466
-- title:
--   aes_v8_ctr32_encrypt_blocks_unroll12_eor3 — every run from a valid call reaches its return and gives the memory back (Debian's OpenSSL, AArch64)
-- statement:
--   One run of the counter-mode routine `aes_v8_ctr32_encrypt_blocks_unroll12_eor3` of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, bundle `AesGcmDebianCt_PlacedObj`) from a valid call reaches a `ret` without executing another one, and the state after that `ret` is a correct return.
--
--   Hypotheses: a placement $pl$ and hook table with `EnvOk`; a state $c$ at the function's address, running, with the code loaded and the low four bits of `sp` zero, whose memory satisfies `ctr32Pre 192` for a ghost value $g$, separately from the library's data objects in their initial state and a frame $F$ (bundle `AesGcmDebianCt_Spec`: at least one block, the $16 \cdot$ `x2` input bytes and as many output bytes, at most $2^{36}$ bytes, 244 `AES_KEY` bytes with round count 10, 12 or 14, whatever the round keys, the 16-byte counter block, and a 192-byte stack frame).
--
--   Conclusion, stated as an induction principle: let $R$ be any predicate on states such that (i) $R(s)$ holds whenever $s$ is running, the instruction fetched at $s$ is `ret r`, and the state $f$ after executing it satisfies `Returned c f`, `CallingConventionPreserved c f` and `ctr32Ret 192 pl g c F f` (bundle `AesGcmDebianCt_Calls`: as many bytes written at the output as there are input bytes, the input, key and counter block unchanged, the stack frame, the data objects and $F$); and (ii) $R(s)$ holds whenever $s$ is running, the instruction $i$ fetched at $s$ is not a `ret`, and $R$ holds of the state after executing $i$. Then $R(c)$. In other words, the least predicate closed under (i) and (ii) holds at $c$: there is a finite execution from $c$ through instructions other than `ret`, all states running, to a `ret` whose result is such a return.
--
--   The statement says nothing about the values of the output bytes and nothing about observations; it is the single-run half of the constant-time proof of this routine.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, aes_v8_ctr32_encrypt_blocks_unroll12_eor3 of crypto/aes/asm/aesv8-armx.pl (OpenSSL 3.5.9), as Debian assembles it: one run reaches its ret and returns the memory of the call

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

open Arm64 Arm64.Obj

theorem reaches_ret_aes_v8_ctr32_encrypt_blocks_unroll12_eor3 (pl : Placement)
    (ex : String → Option (State → State)) (hE : EnvOk pl ex) (g : Ctr32Ghost) (F : SepProp)
    (c : State)
    (hpc : c.pc = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")
    (hrun : c.status = .Running) (hal : (c.sp &&& 0b1111#64) = 0#64)
    (hcode : (lib.program pl ex).CodeLoaded c.mem)
    (hm : c.mem ⊨ ctr32Pre 192 pl g c ∗ lib.dataInit pl ∗ F)
    (R : State → Prop)
    (hret : ∀ (s : State) (r : Reg), s.status = .Running →
      (lib.program pl ex).fetchMem s.mem s.pc = some (.ret r) →
      Returned c ((lib.program pl ex).evalInst (.ret r) s) →
      CallingConventionPreserved c ((lib.program pl ex).evalInst (.ret r) s) →
      ctr32Ret 192 pl g c F ((lib.program pl ex).evalInst (.ret r) s) → R s)
    (hstep : ∀ (s : State) (i : Instr), s.status = .Running →
      (lib.program pl ex).fetchMem s.mem s.pc = some i → (∀ r : Reg, i ≠ .ret r) →
      R ((lib.program pl ex).evalInst i s) → R s) :
    R c := by
  sorry

end AesGcmDebianCt
