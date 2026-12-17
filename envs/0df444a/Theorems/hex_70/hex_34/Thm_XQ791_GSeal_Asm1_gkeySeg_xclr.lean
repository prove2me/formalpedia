-- Prove2me | Theorems.hex_70.hex_34.Thm_XQ791_GSeal_Asm1_gkeySeg_xclr
-- name    : XQ791.GSeal.Asm1.gkeySeg_xclr
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T16:47:05.865634+00:00
-- url     : https://prove2.me/theorems/7034a3d3-578d-540a-a3c3-698d5634f36e
-- title:
--   XQ791.GSeal.Asm1.gkeySeg_xclr: intermediate lemma of Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyClear.xchacha_seal_clears_key_false`, carved for this platform from the Lean development *Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of two runs of the AArch64 code of BoringSSL's EVP_AEAD_CTX_seal on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statement ChachaPolyClear.xchacha_seal_clears_key_false on prove2.me. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `XQ791.GSeal.Asm1`, with `open Arm64 ChachaPolyCt`, `open XQ789 XQ789.SealErr XQ791.SealAsm1 XQ791.GSeal`):
--
--   ```lean
--   theorem gkeySeg_xclr {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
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
--   **Definitions.** The statement is written with `XQ789.Reach`, `XQ789.SealErr.sp3`, `XQ791.SealAsm1.Loc`, `XQ791.GSeal.Asm1.GAtA`, `XQ791.GSeal.Asm1.GGen` and `XQ791.GSeal.Asm1.GHyp` (definitions bundle `XClr000` of this split).
--
--   **Used by.** The proof of `ChachaPolyClear.xchacha_seal_clears_key_false` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of two runs of the AArch64 code of BoringSSL's EVP_AEAD_CTX_seal on the arm64-semantics v0.80.0 model), Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved; after the statement ChachaPolyClear.xchacha_seal_clears_key_false on prove2.me

import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_d4.hex_0d.Def_XClr000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ791.SealAsm1 XQ791.GSeal

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gkeySeg_xclr {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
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

end XQ791.GSeal.Asm1
end
