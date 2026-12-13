-- Prove2me | Theorems.hex_64.hex_fe.Thm_Q770_rd_off_q807s
-- name    : Q770.rd_off_q807s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T18:38:41.91442+00:00
-- url     : https://prove2.me/theorems/64fe3790-755b-5940-8660-602776c94b3a
-- title:
--   Q770.rd_off_q807s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk`, carved for this platform from the Lean development *Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q770`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem rd_off_q807s (m : Memory) (sp p q w : BitVec 64)
--       (h : (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) ∧ p.toNat + 8 ≤ 2 ^ 64 ∧
--         q.toNat + 8 ≤ 2 ^ 64) : (m.write64 (sp + q) w).read64 (sp + p) = m.read64 (sp + p)
--   ```
--
--   **Used by.** The proof of `Q770.exit_run_q807s` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

theorem rd_off_q807s (m : Memory) (sp p q w : BitVec 64)
    (h : (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) ∧ p.toNat + 8 ≤ 2 ^ 64 ∧
      q.toNat + 8 ≤ 2 ^ 64) : (m.write64 (sp + q) w).read64 (sp + p) = m.read64 (sp + p) := by
  sorry

end Q770
end
