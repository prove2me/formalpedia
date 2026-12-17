-- Prove2me | Theorems.hex_75.hex_d2.Thm_Q791_OpenAsm1_caseB_q853s
-- name    : Q791.OpenAsm1.caseB_q853s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:12:34.547756+00:00
-- url     : https://prove2.me/theorems/75d2012d-3ab8-5f94-892a-5476d9759467
-- title:
--   Q791.OpenAsm1.caseB_q853s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 and ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q791.OpenAsm1`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1`, `open Q791.OpenErr (RA )`):
--
--   ```lean
--   theorem caseB_q853s {k : State → State} (hk : KernelOk k)
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk_v2 (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
--       (env : HeapEnv) (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64)
--       (C : MCtx HInv EInv env p s b2) (v : Iovec) (hv : p.iov = [v]) (W : Bool → State)
--       (hGW : OGen p s b2 W)
--       (hwW : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (W b).mem)
--       (hpcW : ∀ b, (W b).pc = 0x10043b8#64)
--       (ho120 : ∀ b, (W b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1)
--       (hx0 : ∀ b, (W b).regs.read 0#5 = p.q + 8#64) (hx3 : ∀ b, (W b).regs.read 3#5 = p.nonce.1)
--       (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
--       (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length)
--       (hx1 : ∀ b, (W b).regs.read 1#5 = p.iovAt) :
--       Reach k s W (Q791.OpenQ HInv EInv env p s)
--   ```
--
--   **Definitions.** The statement is written with `Q789.Reach`, `Q791.OpenQ`, `Q789.SealErr.Wrote`, `Q789.SealErr.sp3`, `Q791.OpenAsm1.MCtx` and `Q791.OpenAsm1.OGen` (definitions bundle `Q853S000` of this split).
--
--   **Used by.** The proof of `Q791.OpenAsm1.open_asm1_chacha_q853s` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proofs of the seal and open methods (M13, M14, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 and ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_f6.hex_ed.Def_Q853S000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA )

set_option maxHeartbeats 4000000 in
theorem caseB_q853s {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64)
    (C : MCtx HInv EInv env p s b2) (v : Iovec) (hv : p.iov = [v]) (W : Bool → State)
    (hGW : OGen p s b2 W)
    (hwW : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (W b).mem)
    (hpcW : ∀ b, (W b).pc = 0x10043b8#64)
    (ho120 : ∀ b, (W b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1)
    (hx0 : ∀ b, (W b).regs.read 0#5 = p.q + 8#64) (hx3 : ∀ b, (W b).regs.read 3#5 = p.nonce.1)
    (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
    (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length)
    (hx1 : ∀ b, (W b).regs.read 1#5 = p.iovAt) :
    Reach k s W (Q791.OpenQ HInv EInv env p s) := by
  sorry

end Q791.OpenAsm1
end
