-- Prove2me | Theorems.hex_c7.hex_71.Thm_Q791_XOpen_glueOpen_xchacha_of_q853s
-- name    : Q791.XOpen.glueOpen_xchacha_of_q853s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:11:19.5918+00:00
-- url     : https://prove2.me/theorems/c77112cb-2671-56da-9a10-defc6be871ea
-- title:
--   Q791.XOpen.glueOpen_xchacha_of_q853s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 and ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q791.XOpen`, with `open Arm64 ChachaPolyCt`, `open Q789 Q791.GOpen`):
--
--   ```lean
--   theorem glueOpen_xchacha_of_q853s {k : State → State} (hk : KernelOk k)
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk_v2 (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
--       (env : HeapEnv)
--       (hAsm1 : ∀ (p : ApiArgs) (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64),
--         p.tag.2 = p.tagLen → (p.iov.map fun v => v.2.2).sum < callLimit →
--         p.iov.length ≤ 1 → p.adv.length ≤ 1 → StaticSlice k HInv EInv env p s T b2 fs K N R)
--       (hC : ∀ (p : ApiArgs) (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64),
--         p.tag.2 = p.tagLen → (p.iov.map fun v => v.2.2).sum < callLimit →
--         ¬ (p.iov.length ≤ 1 ∧ p.adv.length ≤ 1) → StaticSlice k HInv EInv env p s T b2 fs K N R) :
--       CtCallOut (kernelProgram k) (glueOpenAddr .xchacha)
--       (fun p s => ApiPre HInv EInv env p (glueOpenShape p) s ∧ p.ae = .xchacha ∧ GluePre p s ∧
--         glueOpenOk p s.mem = p.ok)
--       (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueOpenShape p) (fun _ => False) s₀)
--       (fun p w s₀ s => ApiPost HInv EInv env p (glueOpenShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
--         retInt s = boolInt p.ok)
--   ```
--
--   **Definitions.** The statement is written with `Q791.GOpen.StaticSlice` (definitions bundle `Q853S000` of this split).
--
--   **Used by.** The proof of `Q791.GOpenC.glueOpen_xchacha_q853s` of this split imports it.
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

namespace Q791.XOpen

open Q789 Q791.GOpen

theorem glueOpen_xchacha_of_q853s {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv)
    (hAsm1 : ∀ (p : ApiArgs) (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64),
      p.tag.2 = p.tagLen → (p.iov.map fun v => v.2.2).sum < callLimit →
      p.iov.length ≤ 1 → p.adv.length ≤ 1 → StaticSlice k HInv EInv env p s T b2 fs K N R)
    (hC : ∀ (p : ApiArgs) (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64),
      p.tag.2 = p.tagLen → (p.iov.map fun v => v.2.2).sum < callLimit →
      ¬ (p.iov.length ≤ 1 ∧ p.adv.length ≤ 1) → StaticSlice k HInv EInv env p s T b2 fs K N R) :
    CtCallOut (kernelProgram k) (glueOpenAddr .xchacha)
    (fun p s => ApiPre HInv EInv env p (glueOpenShape p) s ∧ p.ae = .xchacha ∧ GluePre p s ∧
      glueOpenOk p s.mem = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueOpenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (glueOpenShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok) := by
  sorry

end Q791.XOpen
end
