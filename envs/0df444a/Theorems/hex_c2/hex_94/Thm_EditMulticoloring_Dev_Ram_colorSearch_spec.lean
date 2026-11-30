-- Prove2me | Theorems.hex_c2.hex_94.Thm_EditMulticoloring_Dev_Ram_colorSearch_spec
-- name    : EditMulticoloring.Dev.Ram.colorSearch_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-19T15:32:27.23161+00:00
-- url     : https://prove2.me/theorems/c294aab8-c668-47cf-a4c4-99c00062569d
-- title:
--   EditMulticoloring.Dev.Ram.colorSearch_spec (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `EditMulticoloring.Code.ram_programs`, carved for this platform from the Lean development *RAM programs for the explicit edit codes of the multicoloring construction (STOC 2027 submission 819): encoder and decoder written in a structured language compiled to the mission's RAM model, with exact outputs and bit-cost bounds* by the submitter, written with Claude. The statement and its proof are that development's. It formalizes the leaf `EditMulticoloring.Code.ram_programs` of the goal of the prove2.me mission Explicit Edit Codes via Multicoloring (STOC 2027 submission 819). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `EditMulticoloring.Dev.Ram`, with `open EditMulticoloring.Code`):
--
--   ```lean
--   theorem colorSearch_spec (g : ℕ) (s : HS) (p W Q K J DG Ms : ℕ) (ids : ℕ → ℕ)
--       (hctx : GFCtx s g p W) (hp : p ≠ 0) (hpW : p < 2 ^ W) (hQ0 : 0 < Q) (hQW : Q ≤ 2 ^ W)
--       (h16 : s.regs (g + 16) = DG) (h18 : s.regs (g + 18) = K) (h24 : s.regs (g + 24) = Q)
--       (h26 : s.regs (g + 26) = J) (hrows : Rows s DG K Q J ids)
--       (hMs : p * 2 ^ (2 * W) + 6 * 2 ^ (2 * W) + DG + (J + 2) * K + J ≤ Ms) :
--       let st' := (colorSearch g).exec inp s
--       st'.regs (g + 27) = ((List.range Q).find? (okAt Q p K ids J)).getD 0 ∧
--       (∀ r, KeepS g r → st'.regs r = s.regs r) ∧ st'.mem = s.mem ∧
--       (colorSearch g).cost inp B s ≤
--         (Q * ((J + 1) * (K * (36 * W + 24) + 15)) + 3 * Q + 5) * kappa B (RAM.bits Ms)
--   ```
--
--   **Definitions.** The statement is written with `EditMulticoloring.Dev.Ram.GFCtx`, `EditMulticoloring.Dev.Ram.HS`, `EditMulticoloring.Dev.Ram.KeepS`, `EditMulticoloring.Dev.Ram.Rows`, `EditMulticoloring.Dev.Ram.colorSearch`, `EditMulticoloring.Dev.Ram.kappa`, `EditMulticoloring.Dev.Ram.okAt`, `EditMulticoloring.Dev.Ram.Cmd.cost` and `EditMulticoloring.Dev.Ram.Cmd.exec` (definitions bundle `EMRamB000` of this split).
--
--   **Used by.** The proof of `EditMulticoloring.Dev.Ram.colorOf_spec` of this split imports it.
-- source:
--   the submitter, written with Claude, RAM programs for the explicit edit codes of the multicoloring construction (STOC 2027 submission 819): encoder and decoder written in a structured language compiled to the mission's RAM model, with exact outputs and bit-cost bounds; after the leaf `EditMulticoloring.Code.ram_programs` of the goal of the prove2.me mission Explicit Edit Codes via Multicoloring (STOC 2027 submission 819)

import Mathlib
import Definitions.hex_cd.hex_c5.Def_EditMulticoloring_Code_Construction
import Definitions.hex_c3.hex_fb.Def_EditMulticoloring_Code_Machine
import Definitions.hex_16.hex_e2.Def_EMRamB000

section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace EditMulticoloring.Dev.Ram

open EditMulticoloring.Code

section Search
variable (inp : ℕ → ℕ) (B : ℕ)

theorem colorSearch_spec (g : ℕ) (s : HS) (p W Q K J DG Ms : ℕ) (ids : ℕ → ℕ)
    (hctx : GFCtx s g p W) (hp : p ≠ 0) (hpW : p < 2 ^ W) (hQ0 : 0 < Q) (hQW : Q ≤ 2 ^ W)
    (h16 : s.regs (g + 16) = DG) (h18 : s.regs (g + 18) = K) (h24 : s.regs (g + 24) = Q)
    (h26 : s.regs (g + 26) = J) (hrows : Rows s DG K Q J ids)
    (hMs : p * 2 ^ (2 * W) + 6 * 2 ^ (2 * W) + DG + (J + 2) * K + J ≤ Ms) :
    let st' := (colorSearch g).exec inp s
    st'.regs (g + 27) = ((List.range Q).find? (okAt Q p K ids J)).getD 0 ∧
    (∀ r, KeepS g r → st'.regs r = s.regs r) ∧ st'.mem = s.mem ∧
    (colorSearch g).cost inp B s ≤
      (Q * ((J + 1) * (K * (36 * W + 24) + 15)) + 3 * Q + 5) * kappa B (RAM.bits Ms) := by
  sorry

end Search

end EditMulticoloring.Dev.Ram
end
