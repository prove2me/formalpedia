-- Prove2me | Theorems.hex_73.hex_f2.Thm_Q789_SealErr_exec_movz32_q853x
-- name    : Q789.SealErr.exec_movz32_q853x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:07:42.073196+00:00
-- url     : https://prove2.me/theorems/73f2b3fd-154d-5ade-8a7b-658214f95066
-- title:
--   Q789.SealErr.exec_movz32_q853x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q789.SealErr`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem exec_movz32_q853x (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
--       execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
--         = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 }
--   ```
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, `Q791.Ctx.ctx_getIv_q853x`, `Q791.Ctx.ctx_tagLen_q853x`, `Q798.Init.ctx_initDir_q853x`, `Q798.Init.ctx_init_q853x`, `Q798.Init.ctx_new_q853x`, `Q798.Init.dir_pathC_q853x`, `Q798.Init.init_pathA_q853x`, `Q798.Init.new_pro_q853x`, `Q798.OpenvX.ctx_openv_q853x`, `Q798.OpenvX.from_setup_q853x`, `Q798.OpenvdW.ctx_openGather_q853x`, `Q798.SealW.atCallS_q853x`, `Q798.SealW.callS_q853x`, `Q798.SealW.ctx_sealScatter_q853x` and `Q798.SealW.ctx_seal__q853x` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem exec_movz32_q853x (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  sorry

end Q789.SealErr
end
