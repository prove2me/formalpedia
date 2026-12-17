-- Prove2me | Theorems.hex_c8.hex_92.Thm_Q791_GSealC_branchC_q853s
-- name    : Q791.GSealC.branchC_q853s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:54:34.379579+00:00
-- url     : https://prove2.me/theorems/c8927e76-8200-5c3c-b8a6-248acc7bffe7
-- title:
--   Q791.GSealC.branchC_q853s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 and ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q791.GSealC`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2`):
--
--   ```lean
--   theorem branchC_q853s {k : State → State} (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat)
--       (Q : (Bool → State) → Prop) (V : Bool → State) (H : GHyp p s b2 fs)
--       (hm : GMid0 Te p.stackLo b2 p.tagLen V)
--       (hTw : ∀ b, Wrote (stackBelow p.stackLo (s b).sp) (s b).mem (Te b).mem)
--       (hrwT : ∀ b (o n : Nat), o + n ≤ 120 → RwN (Te b).mem (b2 + BitVec.ofNat 64 o) n)
--       (hx1 : ∀ b, (Te b).regs.read 1#5 = p.iovAt)
--       (hx2 : ∀ b, (Te b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length)
--       (hx3 : ∀ b, (Te b).regs.read 3#5 = p.tag.1)
--       (hx4 : ∀ b, (Te b).regs.read 4#5 = BitVec.ofNat 64 p.tag.2)
--       (hx5 : ∀ b, (Te b).regs.read 5#5 = p.cell)
--       (hx7 : ∀ b, (Te b).regs.read 7#5 = BitVec.ofNat 64 12)
--       (ha0 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 96) = p.advAt)
--       (ha1 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 104) = BitVec.ofNat 64 p.adv.length)
--       (htg : p.tag.2 < 2 ^ 64) (htl : p.tagLen < 2 ^ 64) (hok : p.tagLen ≤ p.tag.2)
--       (hc : 2 < p.iov.length ∨ 1 < p.adv.length) (hn64 : 24 * p.iov.length < 2 ^ 64)
--       (hadv64 : p.adv.length < 2 ^ 64)
--       (hmem : ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
--         (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
--         (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
--           = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h))
--       (hsum : (p.iov.map fun v => v.2.2).sum < callLimit)
--       (hcont : ∀ W : Bool → State, AtC p b2 V W → Reach k s W Q) :
--       Reach k s V Q
--   ```
--
--   **Definitions.** The statement is written with `Q789.Reach`, `Q789.RwN`, `Q789.SealErr.Wrote`, `Q791.GSeal.GMid0`, `Q791.GSealC.AtC` and `Q791.GSeal.Asm1.GHyp` (definitions bundle `Q853S000` of this split).
--
--   **Used by.** The proof of `Q791.GSealC.gseal_cN_q853s` of this split imports it.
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

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem branchC_q853s {k : State → State} (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (H : GHyp p s b2 fs)
    (hm : GMid0 Te p.stackLo b2 p.tagLen V)
    (hTw : ∀ b, Wrote (stackBelow p.stackLo (s b).sp) (s b).mem (Te b).mem)
    (hrwT : ∀ b (o n : Nat), o + n ≤ 120 → RwN (Te b).mem (b2 + BitVec.ofNat 64 o) n)
    (hx1 : ∀ b, (Te b).regs.read 1#5 = p.iovAt)
    (hx2 : ∀ b, (Te b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length)
    (hx3 : ∀ b, (Te b).regs.read 3#5 = p.tag.1)
    (hx4 : ∀ b, (Te b).regs.read 4#5 = BitVec.ofNat 64 p.tag.2)
    (hx5 : ∀ b, (Te b).regs.read 5#5 = p.cell)
    (hx7 : ∀ b, (Te b).regs.read 7#5 = BitVec.ofNat 64 12)
    (ha0 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 96) = p.advAt)
    (ha1 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 104) = BitVec.ofNat 64 p.adv.length)
    (htg : p.tag.2 < 2 ^ 64) (htl : p.tagLen < 2 ^ 64) (hok : p.tagLen ≤ p.tag.2)
    (hc : 2 < p.iov.length ∨ 1 < p.adv.length) (hn64 : 24 * p.iov.length < 2 ^ 64)
    (hadv64 : p.adv.length < 2 ^ 64)
    (hmem : ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h))
    (hsum : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hcont : ∀ W : Bool → State, AtC p b2 V W → Reach k s W Q) :
    Reach k s V Q := by
  sorry

end Q791.GSealC
end
