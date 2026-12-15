-- Prove2me | Theorems.hex_aa.hex_e4.Thm_ChachaPolyCt_ml2_nontrivialFreeOk_v2
-- name    : ChachaPolyCt.ml2_nontrivialFreeOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T02:28:09.312064+00:00
-- url     : https://prove2.me/theorems/aae480b3-2b97-5748-8e92-a27a9097d59f
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — nontrivial_free as a constant-time internal call (second edition)
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, beneath the core statements `ChachaPolyCt.minv_mallocImplZOk_nested_v4` and `ChachaPolyCt.minv_libcFreeOk_nested_v4` (musl 1.2.5 mallocng), over the level-2 vocabulary of bundle `Def_ChachaPolyCt_ML2` and `AvailNotLazy` of bundle `Def_ChachaPolyCt_MInv_v4`.
--
--   `nontrivial_free(g, idx)` (`0x100b320`, called from `__libc_free` at `0x100ba90` and from itself, through the inlined `free_group` of a nested group, at `0x100b720`; `okay_to_free`, `dequeue`, `queue`, `activate_group`, `free_meta`, `get_meta` inlined): releases the vacated slot `idx` of the group at `gPos`, frees emptied groups as `okay_to_free` decides (the nested ones up the chain of parents), and returns in `x0`, `x1` the mapping its caller must unmap (`FreedMap`). It makes no system call: permissions, VM metadata, the program break and the physical budget are unchanged.
--
--   Second edition of `ChachaPolyCt.ml2_nontrivialFreeOk`: the precondition and the postcondition also say `AvailNotLazy` (no byte of the `meta_area` pages not yet carved is marked lazily freed), for the entry and the returned pure state. The first edition is not false; the clause is added so that `__libc_free`'s proof over `MInv_v4` carries `AvailNotLazy` across the call (the call changes no VM metadata and no `meta_area` page is carved, so the fact is kept). The first edition is superseded rather than kept so that the free path has one contract.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's nontrivial_free as a constant-time internal call, second edition (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4

open ChachaPolyCt

theorem ChachaPolyCt.ml2_nontrivialFreeOk_v2 :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
          ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
            s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
          s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
          w.rs = p.rs ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
          MBody env p.L w.st p.rs p.fl s ∧
          FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)) := by
  sorry
