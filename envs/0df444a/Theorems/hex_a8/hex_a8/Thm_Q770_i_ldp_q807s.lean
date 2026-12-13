-- Prove2me | Theorems.hex_a8.hex_a8.Thm_Q770_i_ldp_q807s
-- name    : Q770.i_ldp_q807s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T18:44:56.522362+00:00
-- url     : https://prove2.me/theorems/a8a885ca-e9f3-5708-9d82-bb8ef011383a
-- title:
--   Q770.i_ldp_q807s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk`, carved for this platform from the Lean development *Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q770`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem i_ldp_q807s (he : Entry e) (o : Nat) (a b : BitVec 5) (base : Reg) (off ea eb va vb : BitVec 64)
--       (hc : Code m)
--       (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
--       (hdec : decode (word o) = some (.ldp .W64 false (.gpr a) (.gpr b) (.Offset base off)))
--       (ha : (a == 31#5) = false) (hb : (b == 31#5) = false)
--       (hal : checkAddrSPAligned (mk e r sp pc ps m) (.Offset base off) = true)
--       (hea : (mk e r sp pc ps m).readReg64 base + off = ea) (heb : ea + 8#64 = eb)
--       (hw : m.canRead ea 8 = true) (hw2 : m.canRead eb 8 = true)
--       (hva : m.read64 ea = va) (hvb : m.read64 eb = vb)
--       (hrest : Run k e (mk e (upd (upd r a va) b vb) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
--       Run k e (mk e r sp pc ps m) s' (.pc pc :: [.memRead ea 8, .memRead eb 8] ++ tr)
--   ```
--
--   **Definitions.** The statement is written with `Q770.Code`, `Q770.Entry`, `Q770.Run`, `Q770.SpLe`, `Q770.mk`, `Q770.upd` and `Q770.word` (definitions bundle `Q807S000` of this split).
--
--   **Used by.** The proof of `Q770.exit_run_q807s` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_f2.hex_32.Def_Q807S000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable (k : State → State) (e : State)

variable {k e}

section Forms

variable {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState} {m : Memory}

variable {s' : State} {tr : List Effect}

theorem i_ldp_q807s (he : Entry e) (o : Nat) (a b : BitVec 5) (base : Reg) (off ea eb va vb : BitVec 64)
    (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr a) (.gpr b) (.Offset base off)))
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false)
    (hal : checkAddrSPAligned (mk e r sp pc ps m) (.Offset base off) = true)
    (hea : (mk e r sp pc ps m).readReg64 base + off = ea) (heb : ea + 8#64 = eb)
    (hw : m.canRead ea 8 = true) (hw2 : m.canRead eb 8 = true)
    (hva : m.read64 ea = va) (hvb : m.read64 eb = vb)
    (hrest : Run k e (mk e (upd (upd r a va) b vb) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [.memRead ea 8, .memRead eb 8] ++ tr) := by
  sorry

end Forms

end Q770
end
