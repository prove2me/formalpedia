-- Prove2me | Theorems.hex_4d.hex_08.Thm_AesGcmDebianAll_Bs_Main_big_ok_bs
-- name    : AesGcmDebianAll.Bs.Main.big_ok_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:38.531582+00:00
-- url     : https://prove2.me/theorems/4d0878d8-2672-572a-806c-226d0e6f38e7
-- title:
--   AesGcmDebianAll.Bs.Main.big_ok_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs.Main`, with `open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem big_ok_bs (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex)
--       (hpc : c.s0.pc = Af c.pl 0) (hC : (P c.pl c.ex).CodeLoaded c.s0.mem) (h8 : 8 ≤ c.n)
--       (hr : EntryRegs c c.s0.regs.regs) (hm : c.Mem c.s0.mem 0 (memRegion c.T (frB c.nr)))
--       {Q : State → Prop} (hQ : Fin c Q) : Reach cpu (P c.pl c.ex) c.s0 Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmDebianAll.Bs.Main.Af`, `AesGcmDebianAll.Bs.Main.Bits`, `AesGcmDebianAll.Bs.Main.EntryRegs`, `AesGcmDebianAll.Bs.Main.Fin`, `AesGcmDebianAll.Bs.Main.Run`, `AesGcmDebianAll.Bs.Main.frB`, `AesGcmDebianAll.Bs.Main.Run.Mem`, `AesGcmDebianAll.Bs.Main.Run.T` and `AesGcmDebianAll.Bs.Main.Run.nr` (definitions bundle `BsD000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr
import Definitions.hex_78.hex_c0.Def_BsD000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197
  AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

theorem big_ok_bs (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex)
    (hpc : c.s0.pc = Af c.pl 0) (hC : (P c.pl c.ex).CodeLoaded c.s0.mem) (h8 : 8 ≤ c.n)
    (hr : EntryRegs c c.s0.regs.regs) (hm : c.Mem c.s0.mem 0 (memRegion c.T (frB c.nr)))
    {Q : State → Prop} (hQ : Fin c Q) : Reach cpu (P c.pl c.ex) c.s0 Q := by
  sorry

end AesGcmDebianAll.Bs.Main
end
