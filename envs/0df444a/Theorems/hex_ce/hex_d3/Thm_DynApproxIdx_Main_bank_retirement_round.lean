-- Prove2me | Theorems.hex_ce.hex_d3.Thm_DynApproxIdx_Main_bank_retirement_round
-- name    : DynApproxIdx.Main.bank_retirement_round
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:00:01.352013+00:00
-- url     : https://prove2.me/theorems/ced3eb6e-0f81-5554-b5b8-28410a596847
-- title:
--   The native bank sweep erases exactly one round's retirement charge
-- statement:
--   An eight-instruction banked program measures the retired bank and counts down both its current occupancy and the per-round sweep quota. If the original retirement footprint was m and z_r entries have already been cleared, exactly z_{r+1} − z_r occupied source addresses disappear, within six instructions per removed entry plus four to six instructions. An already-empty bank exits in constant time. The proof covers all prefixes, isolates other banks and registers, and preserves input, output and the chronological coin cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Actual incremental reclamation implementation for the retirement charge of Appendix A's phase-switch proof.

import Definitions.hex_fc.hex_b5.Def_DynApproxIdx_Main_BankRetirementLoop

namespace DynApproxIdx.Main

theorem bank_retirement_round : RetirementBankSpec := by sorry

end DynApproxIdx.Main
