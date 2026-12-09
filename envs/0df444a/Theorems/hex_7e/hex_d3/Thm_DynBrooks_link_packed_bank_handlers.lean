-- Prove2me | Theorems.hex_7e.hex_d3.Thm_DynBrooks_link_packed_bank_handlers
-- name    : DynBrooks.link_packed_bank_handlers
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:26:42.551423+00:00
-- url     : https://prove2.me/theorems/7ed3338b-6e8b-5c65-8492-780be1b90ee5
-- title:
--   Link four packed bank handlers and compile every direct word-RAM instruction
-- statement:
--   For any finite direct sparse-bank RAM program, assemble its four width-independent bank-operation handlers into a single finite physical word-RAM program. All direct instructions, jumps, random words, blocking input, and halts have their exact source behavior. Each direct operation takes one or two ordinary instructions. Both a completion at a boundary and the absence of an intervening completion are preserved. An undefined source address stays stuck, including far-forward jumps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original linked compiler and direct-instruction correctness for the sparse-bank word-RAM reduction.

import Definitions.hex_11.hex_3c.Def_DynBrooks_PackedBankHandlers

namespace DynBrooks

theorem link_packed_bank_handlers (L : BankProgram) (hd : L.direct) (H : PackedBankHandlers L) (w : ℕ)
    (hw : H.w₀ ≤ w) : Nonempty (BankStepEncoding L (linkPackedBanks H) H.E H.C w) := by sorry

end DynBrooks
