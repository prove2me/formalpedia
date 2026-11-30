-- Prove2me | Theorems.hex_d7.hex_bd.Thm_EditMulticoloring_Dev_Ram_readW_spec
-- name    : EditMulticoloring.Dev.Ram.readW_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-19T15:35:30.942678+00:00
-- url     : https://prove2.me/theorems/d7bd1cc3-b7a0-4189-a619-f5dff9ee91d8
-- title:
--   EditMulticoloring.Dev.Ram.readW_spec (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `EditMulticoloring.Code.ram_programs`, carved for this platform from the Lean development *RAM programs for the explicit edit codes of the multicoloring construction (STOC 2027 submission 819): encoder and decoder written in a structured language compiled to the mission's RAM model, with exact outputs and bit-cost bounds* by the submitter, written with Claude. The statement and its proof are that development's. It formalizes the leaf `EditMulticoloring.Code.ram_programs` of the goal of the prove2.me mission Explicit Edit Codes via Multicoloring (STOC 2027 submission 819). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `EditMulticoloring.Dev.Ram`, with `open EditMulticoloring.Code`):
--
--   ```lean
--   theorem readW_spec (r : ℕ) (s : HS) (V M : ℕ)
--       (hV : ∀ i < s.regs (r + 2), inp (s.cur + i) ≤ V)
--       (hM : s.regs r + s.regs (r + 1) + s.regs (r + 2) + s.cur + V + 1 ≤ M) :
--       (∀ i < s.regs (r + 2), ((readW r).exec inp s).arr (s.regs r) (s.regs (r + 1) + i) =
--         inp (s.cur + i) - 1) ∧
--       (∀ y i, ¬ (y = s.regs r ∧ s.regs (r + 1) ≤ i ∧ i < s.regs (r + 1) + s.regs (r + 2)) →
--         ((readW r).exec inp s).arr y i = s.arr y i) ∧
--       ((readW r).exec inp s).regs (r + 3) = runLen inp s.cur (s.regs (r + 2)) ∧
--       (∀ r', (r' < r + 3 ∨ r + 9 ≤ r') → ((readW r).exec inp s).regs r' = s.regs r') ∧
--       ((readW r).exec inp s).cur = s.cur + s.regs (r + 2) ∧
--       ((readW r).exec inp s).out = s.out ∧
--       (readW r).cost inp B s ≤ (11 * s.regs (r + 2) + 6) * kappa B (RAM.bits M)
--   ```
--
--   **Definitions.** The statement is written with `EditMulticoloring.Dev.Ram.HS`, `EditMulticoloring.Dev.Ram.kappa`, `EditMulticoloring.Dev.Ram.readW`, `EditMulticoloring.Dev.Ram.runLen`, `EditMulticoloring.Dev.Ram.Cmd.cost`, `EditMulticoloring.Dev.Ram.Cmd.exec` and `EditMulticoloring.Dev.Ram.HS.arr` (definitions bundle `EMRamB000` of this split).
--
--   **Used by.** The proofs of `EditMulticoloring.Dev.Ram.decPre_spec` and `EditMulticoloring.Dev.Ram.encB_spec` of this split import it.
-- source:
--   the submitter, written with Claude, RAM programs for the explicit edit codes of the multicoloring construction (STOC 2027 submission 819): encoder and decoder written in a structured language compiled to the mission's RAM model, with exact outputs and bit-cost bounds; after the leaf `EditMulticoloring.Code.ram_programs` of the goal of the prove2.me mission Explicit Edit Codes via Multicoloring (STOC 2027 submission 819)

import Mathlib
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

section Utils
variable (inp : ℕ → ℕ) (B : ℕ)

theorem readW_spec (r : ℕ) (s : HS) (V M : ℕ)
    (hV : ∀ i < s.regs (r + 2), inp (s.cur + i) ≤ V)
    (hM : s.regs r + s.regs (r + 1) + s.regs (r + 2) + s.cur + V + 1 ≤ M) :
    (∀ i < s.regs (r + 2), ((readW r).exec inp s).arr (s.regs r) (s.regs (r + 1) + i) =
      inp (s.cur + i) - 1) ∧
    (∀ y i, ¬ (y = s.regs r ∧ s.regs (r + 1) ≤ i ∧ i < s.regs (r + 1) + s.regs (r + 2)) →
      ((readW r).exec inp s).arr y i = s.arr y i) ∧
    ((readW r).exec inp s).regs (r + 3) = runLen inp s.cur (s.regs (r + 2)) ∧
    (∀ r', (r' < r + 3 ∨ r + 9 ≤ r') → ((readW r).exec inp s).regs r' = s.regs r') ∧
    ((readW r).exec inp s).cur = s.cur + s.regs (r + 2) ∧
    ((readW r).exec inp s).out = s.out ∧
    (readW r).cost inp B s ≤ (11 * s.regs (r + 2) + 6) * kappa B (RAM.bits M) := by
  sorry

end Utils

end EditMulticoloring.Dev.Ram
end
