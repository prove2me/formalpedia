-- Prove2me | Theorems.hex_4a.hex_11.Thm_Q770_i_ldp_q854s
-- name    : Q770.i_ldp_q854s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T18:57:24.223481+00:00
-- url     : https://prove2.me/theorems/4a11a30d-3ddd-5c66-a660-17fd24cc85dd
-- title:
--   Q770.i_ldp_q854s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk_v2`, carved for this platform from the Lean development *Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q770`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem i_ldp_q854s (he : Entry e) (o : Nat) (a b : BitVec 5) (base : Reg) (off ea eb va vb : BitVec 64)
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
--   **Definitions.** The statement is written with `Q770.Code`, `Q770.Entry` and `Q770.Run` (definitions bundle `Q854S000` of this split); `Q770.SpLe` (definitions bundle `Q854S001` of this split); `Q770.mk`, `Q770.upd` and `Q770.word` (definitions bundle `Q854S003` of this split).
--
--   **Used by.** The proof of `Q770.exit_run_q854s` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; ported: q807's startup/exit development, ported to the heap-repair (_v2) statements and the published instance layer; after the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_b5.hex_43.Def_Q854S001
import Definitions.hex_0c.hex_fb.Def_Q854S003

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable (k : State → State) (e : State)

variable {k e}

section Forms

variable {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState} {m : Memory}

variable {s' : State} {tr : List Effect}

theorem i_ldp_q854s (he : Entry e) (o : Nat) (a b : BitVec 5) (base : Reg) (off ea eb va vb : BitVec 64)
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
