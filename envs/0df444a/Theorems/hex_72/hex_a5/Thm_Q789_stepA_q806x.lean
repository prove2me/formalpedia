-- Prove2me | Theorems.hex_72.hex_a5.Thm_Q789_stepA_q806x
-- name    : Q789.stepA_q806x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:09.799688+00:00
-- url     : https://prove2.me/theorems/72a51839-1e82-5499-8c8f-2734d3fd4087
-- title:
--   Q789.stepA_q806x: intermediate lemma of Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q789`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem stepA_q806x (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
--       (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
--       (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
--       (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
--       (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
--       (hx : ∀ b, execInstPure i (S b) = f b (S b))
--       (h : Reach k s₀ (fun b => f b (S b)) Q)
--       (hm : ¬ InMain pcv := by unfold InMain; decide)
--       (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
--         by intro b h; exact h) : Reach k s₀ S Q
--   ```
--
--   **Definitions.** The statement is written with `Q789.Good`, `Q789.Reach` and `Q789.word` (definitions bundle `Q806X000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, `Q791.Ctx.ctx_cleanup_q806x`, `Q791.Ctx.ctx_getIv_q806x`, `Q791.Ctx.ctx_tagLen_q806x`, `Q798.Init.ctx_free_q806x`, `Q798.Init.ctx_initDir_q806x`, `Q798.Init.ctx_init_q806x`, `Q798.Init.ctx_new_q806x`, `Q798.Init.init_pathA_q806x`, `Q798.Init.init_prefix_q806x`, `Q798.Init.new_pro_q806x`, `Q798.OpenvX.ctx_openv_q806x`, `Q798.OpenvX.from_setup_q806x`, `Q798.OpenvdW.ctx_openGather_q806x`, `Q798.SealW.callS_q806x`, `Q798.SealW.ctx_sealScatter_q806x` and `Q798.SealW.ctx_seal__q806x` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000

section

open Arm64 ChachaPolyCt

namespace Q789

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem stepA_q806x (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
      by intro b h; exact h) : Reach k s₀ S Q := by
  sorry

end Q789
end
