-- Prove2me | Theorems.hex_c9.hex_cd.Thm_Q812NF_nf_of_obl_q837l
-- name    : Q812NF.nf_of_obl_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:34:33.783013+00:00
-- url     : https://prove2.me/theorems/c9cde67a-7de4-5524-9862-7cb2d6149276
-- title:
--   Q812NF.nf_of_obl_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812NF`, with `open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF`, `open Q812C (TR)`, `open Q812L2`):
--
--   ```lean
--   theorem nf_of_obl_q837l (h : ∀ k, Arm64Ct.KernelOk k → JAz k ∧ OB k ∧ OC k ∧ OD k ∧ OE k) :
--       ∀ k, Arm64Ct.KernelOk k → ∀ env,
--         Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
--           (Arm64Ct.kernelProgram k) 0x100b320#64
--           (fun (p : MArgs) s =>
--             Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧
--               MSecPre env p s ∧
--             ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
--             ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
--               s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
--           (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
--           (fun p (w : MOut) s₀ s =>
--             MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
--             (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
--             s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
--             w.rs = p.rs ∧
--             Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
--             MBody env p.L w.st p.rs p.fl s ∧
--             FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1))
--   ```
--
--   **Definitions.** The statement is written with `Q812NF.JAz`, `Q812NF.OB`, `Q812NF.OC`, `Q812NF.OD` and `Q812NF.OE` (definitions bundle `Q837L000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.ml2_nontrivialFreeOk_v2` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000

section

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812NF

open Q812C (TR)
open Q812L2

variable {k : State → State}

theorem nf_of_obl_q837l (h : ∀ k, Arm64Ct.KernelOk k → JAz k ∧ OB k ∧ OC k ∧ OD k ∧ OE k) :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧
            MSecPre env p s ∧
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

end Q812NF
end
