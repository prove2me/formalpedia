-- Prove2me | Theorems.hex_a9.hex_9d.Thm_Q791_OpenC_open_c_chacha_q806s
-- name    : Q791.OpenC.open_c_chacha_q806s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:21.337728+00:00
-- url     : https://prove2.me/theorems/a99dc5cb-293a-5ee2-9e28-d4599622ebfe
-- title:
--   Q791.OpenC.open_c_chacha_q806s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk and ChachaPolyCt.glueOpenOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q791.OpenC`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2`, `open Q791.OpenErr (RA )`):
--
--   ```lean
--   theorem open_c_chacha_q806s {k : State → State} (hk : KernelOk k)
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
--       (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
--       (hpc : ∀ b, (s b).pc = glueOpenAddr .chacha) (hrun : ∀ b, (s b).status = .Running)
--       (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
--       (hpre : ∀ b, OpenPre HInv EInv env p (s b))
--       (hlow : LowEq p.sec (s false) (s true))
--       (hnonce : p.nonce.2 = 12) (htag : p.tag.2 = p.tagLen)
--       (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
--       (hc : 1 < p.iov.length ∨ 1 < p.adv.length) :
--       Q789.Reach k s s (OpenQ HInv EInv env p s)
--   ```
--
--   **Definitions.** The statement is written with `Q789.Reach`, `Q791.OpenPre` and `Q791.OpenQ` (definitions bundle `Q806S000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.glueOpenOk_of_heapOk_errOk` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proofs of the seal and open methods (M13, M14) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk and ChachaPolyCt.glueOpenOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_3f.hex_1b.Def_Q806S000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2
open Q791.OpenErr (RA )

set_option maxHeartbeats 4000000 in
theorem open_c_chacha_q806s {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueOpenAddr .chacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, OpenPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hnonce : p.nonce.2 = 12) (htag : p.tag.2 = p.tagLen)
    (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hc : 1 < p.iov.length ∨ 1 < p.adv.length) :
    Q789.Reach k s s (OpenQ HInv EInv env p s) := by
  sorry

end Q791.OpenC
end
