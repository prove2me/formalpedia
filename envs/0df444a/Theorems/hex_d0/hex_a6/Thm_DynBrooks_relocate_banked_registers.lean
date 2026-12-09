-- Prove2me | Theorems.hex_d0.hex_a6.Thm_DynBrooks_relocate_banked_registers
-- name    : DynBrooks.relocate_banked_registers
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:12:43.474276+00:00
-- url     : https://prove2.me/theorems/d0a668db-8c1a-5ab7-9c93-f9ce91d86e0e
-- title:
--   Locally linked banked-machine fragments preserve execution under core register relocation
-- statement:
--   Move every static core-register operand to the register at a fixed offset, leaving actual virtual bank addresses and jump labels intact. On any locally linked direct execution, source and translated configurations agree after every tick on program counter, relocated registers, complete sparse bank memory, input, output and coin cursor. Every core register below the relocation offset retains its original value. Linking is required only on the executed control path, permitting mixed program images and independently placed controller, source, queue, and sweep blocks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Native assembly linking rule for the independently verified word-RAM routines of Appendix A.

import Definitions.hex_e2.hex_ad.Def_DynBrooks_RelocateBankRegisters

namespace DynBrooks

theorem relocate_banked_registers : BankRegLinkSpec := by sorry

end DynBrooks
