-- Prove2me | Theorems.hex_63.hex_e1.Thm_Q791_GSeal_Asm1_gkeySeg_q853s
-- name    : Q791.GSeal.Asm1.gkeySeg_q853s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:12:40.836974+00:00
-- url     : https://prove2.me/theorems/63e1ae8b-24f0-52aa-96ba-9e3edf793a5e
-- title:
--   Q791.GSeal.Asm1.gkeySeg_q853s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 and ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q791.GSeal.Asm1`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal`):
--
--   ```lean
--   theorem gkeySeg_q853s {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
--       (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (Q : (Bool → State) → Prop) (W : Bool → State)
--       (H : GHyp p s b2 fs) (hG : GGen p s Te b2 fs W) (hpc : ∀ b, (W b).pc = 0x1003c7c#64) (hloc : ∀ b, Loc p b2 (W b).mem)
--       (hx0 : ∀ b, (W b).regs.read 0#5 = K) (hx6 : ∀ b, (W b).regs.read 6#5 = N)
--       (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
--       (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length)
--       (hx22 : ∀ b, (W b).regs.read 22#5 = p.iovAt)
--       (hx23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length)
--       (hkey : ∀ b (i : Nat), i < 32 → IsReadable (W b).mem (K + BitVec.ofNat 64 i))
--       (hnr : ∀ b a, InBuf (N, 12) a → IsReadable (W b).mem a)
--       (hns : ∀ a, InBuf (N, 12) a → ¬ stackBelow p.stackLo (sp3 b2) a)
--       (hnb : N.toNat + 12 ≤ 2 ^ 64)
--       (hcont : ∀ T, GAtA p s Te b2 fs T → Reach k s T Q) :
--       Reach k s W Q
--   ```
--
--   **Definitions.** The statement is written with `Q789.Reach`, `Q789.SealErr.sp3`, `Q791.SealAsm1.Loc`, `Q791.GSeal.Asm1.GAtA`, `Q791.GSeal.Asm1.GGen` and `Q791.GSeal.Asm1.GHyp` (definitions bundle `Q853S000` of this split).
--
--   **Used by.** The proof of `Q791.GSeal.Asm1.gseal_asm1N_q853s` of this split imports it.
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

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gkeySeg_q853s {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (Q : (Bool → State) → Prop) (W : Bool → State)
    (H : GHyp p s b2 fs) (hG : GGen p s Te b2 fs W) (hpc : ∀ b, (W b).pc = 0x1003c7c#64) (hloc : ∀ b, Loc p b2 (W b).mem)
    (hx0 : ∀ b, (W b).regs.read 0#5 = K) (hx6 : ∀ b, (W b).regs.read 6#5 = N)
    (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
    (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length)
    (hx22 : ∀ b, (W b).regs.read 22#5 = p.iovAt)
    (hx23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length)
    (hkey : ∀ b (i : Nat), i < 32 → IsReadable (W b).mem (K + BitVec.ofNat 64 i))
    (hnr : ∀ b a, InBuf (N, 12) a → IsReadable (W b).mem a)
    (hns : ∀ a, InBuf (N, 12) a → ¬ stackBelow p.stackLo (sp3 b2) a)
    (hnb : N.toNat + 12 ≤ 2 ^ 64)
    (hcont : ∀ T, GAtA p s Te b2 fs T → Reach k s T Q) :
    Reach k s W Q := by
  sorry

end Q791.GSeal.Asm1
end
