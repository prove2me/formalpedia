-- Prove2me | Theorems.hex_c1.hex_d7.Thm_DynBrooks_overwrite_shared_bank_cell
-- name    : DynBrooks.overwrite_shared_bank_cell
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:09:31.193666+00:00
-- url     : https://prove2.me/theorems/c1d77368-020c-5f90-b4d7-facc701d638d
-- title:
--   An 8-tick word-RAM overwrite preserves the complete packed sparse-bank state
-- statement:
--   A raw write replaces one occupied bank value by any nonzero word. Its finite program reaches the next instruction in exactly eight ticks. The whole concrete storage invariant is reconstructed for the updated bank map, with exactly the same page order, all the same raw minimum keys and all the same cache functions. Only the addressed payload and three even temporary registers may change. Every prefix retains input, output and the random-word position and adds at most four nonzero cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original proof of the complete occupied-to-occupied put case of the packed word-RAM compiler.

import Definitions.hex_1f.hex_13.Def_DynBrooks_SharedBankOverwrite

namespace DynBrooks

theorem overwrite_shared_bank_cell (hput : PackedPutSpec) (hmemory : SharedBankStorageSpec) : SharedBankOverwriteSpec := by sorry

end DynBrooks
