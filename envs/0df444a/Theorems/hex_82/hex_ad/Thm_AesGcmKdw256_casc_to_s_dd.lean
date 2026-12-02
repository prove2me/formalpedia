-- Prove2me | Theorems.hex_82.hex_ad.Thm_AesGcmKdw256_casc_to_s_dd
-- name    : AesGcmKdw256.casc_to_s_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:35:39.258166+00:00
-- url     : https://prove2.me/theorems/82ad1f78-4b46-5a09-a10a-4d537a8dcdd8
-- title:
--   AesGcmKdw256.casc_to_s_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem casc_to_s_dd {k c : Nat} (hc1 : 1 ≤ c) (hc : c ≤ 7) {s t : State} (I : CIn pl ex g m0 k c s)
--       (hpc : t.pc = pl.base + BitVec.ofNat 64 (stOff (c + 1))) (hrun : t.status = .Running)
--       (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = s.sp)
--       (hN : g.N + c = k + 8) (hx : ∀ r, t.regs.regs r = s.regs.regs r) (hm : t.mem = s.mem)
--       (h9 : t.vregs.regs 9#5 = s.vregs.regs 9#5) (h12 : t.vregs.regs 12#5 = s.vregs.regs 12#5)
--       (h16 : t.vregs.regs 16#5 = s.vregs.regs 16#5) (h29 : t.vregs.regs 29#5 = s.vregs.regs 29#5)
--       (hs1 : c ≤ 6 → t.vregs.regs (BitVec.ofNat 5 (c + 1)) = s.vregs.regs 1#5)
--       (hsh : ∀ j, c + 2 ≤ j → j < 8 →
--         t.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 (j - 1)))
--       (hz : t.vregs.regs 17#5 = 0 ∧ t.vregs.regs 18#5 = 0 ∧ t.vregs.regs 19#5 = 0)
--       (h23 : t.vregs.regs 23#5 = s.vregs.regs 23#5)
--       (h22 : t.vregs.regs 22#5 = s.vregs.regs 22#5) (h20 : t.vregs.regs 20#5 = s.vregs.regs 20#5)
--       (h21 : c ≤ 6 → t.vregs.regs 21#5 = s.vregs.regs 21#5)
--       (h21' : c = 7 → t.vregs.regs 21#5 = kara (pw g.H 2) ++ kara (pw g.H 1))
--       (h24 : t.vregs.regs 24#5 = if c + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
--         else kara (pw g.H 4) ++ kara (pw g.H 3))
--       (h30 : t.vregs.regs 30#5 = sub4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))
--       (h31 : t.vregs.regs 31#5 = s.vregs.regs 31#5) :
--       SIn pl ex g m0 k (c + 1) k t
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.P`, `AesGcmKdw.sub4s`, `AesGcmKdw256.CIn`, `AesGcmKdw256.LG`, `AesGcmKdw256.SIn`, `AesGcmKdw256.pw` and `AesGcmKdw256.stOff` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw256.casc1_step_dd`, `AesGcmKdw256.casc2_step_dd`, `AesGcmKdw256.casc3_step_dd`, `AesGcmKdw256.casc4_step_dd`, `AesGcmKdw256.casc5_step_dd`, `AesGcmKdw256.casc6_step_dd` and `AesGcmKdw256.casc7_step_dd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem casc_to_s_dd {k c : Nat} (hc1 : 1 ≤ c) (hc : c ≤ 7) {s t : State} (I : CIn pl ex g m0 k c s)
    (hpc : t.pc = pl.base + BitVec.ofNat 64 (stOff (c + 1))) (hrun : t.status = .Running)
    (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = s.sp)
    (hN : g.N + c = k + 8) (hx : ∀ r, t.regs.regs r = s.regs.regs r) (hm : t.mem = s.mem)
    (h9 : t.vregs.regs 9#5 = s.vregs.regs 9#5) (h12 : t.vregs.regs 12#5 = s.vregs.regs 12#5)
    (h16 : t.vregs.regs 16#5 = s.vregs.regs 16#5) (h29 : t.vregs.regs 29#5 = s.vregs.regs 29#5)
    (hs1 : c ≤ 6 → t.vregs.regs (BitVec.ofNat 5 (c + 1)) = s.vregs.regs 1#5)
    (hsh : ∀ j, c + 2 ≤ j → j < 8 →
      t.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 (j - 1)))
    (hz : t.vregs.regs 17#5 = 0 ∧ t.vregs.regs 18#5 = 0 ∧ t.vregs.regs 19#5 = 0)
    (h23 : t.vregs.regs 23#5 = s.vregs.regs 23#5)
    (h22 : t.vregs.regs 22#5 = s.vregs.regs 22#5) (h20 : t.vregs.regs 20#5 = s.vregs.regs 20#5)
    (h21 : c ≤ 6 → t.vregs.regs 21#5 = s.vregs.regs 21#5)
    (h21' : c = 7 → t.vregs.regs 21#5 = kara (pw g.H 2) ++ kara (pw g.H 1))
    (h24 : t.vregs.regs 24#5 = if c + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3))
    (h30 : t.vregs.regs 30#5 = sub4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))
    (h31 : t.vregs.regs 31#5 = s.vregs.regs 31#5) :
    SIn pl ex g m0 k (c + 1) k t := by
  sorry

end

end AesGcmKdw256
end
