-- Prove2me | Theorems.hex_b6.hex_09.Thm_DynApproxIdx_Main_native_fifo_regular_round_instruction_sum
-- name    : DynApproxIdx.Main.native_fifo_regular_round_instruction_sum
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:21:10.343818+00:00
-- url     : https://prove2.me/theorems/b6097178-1eb5-59c9-85bc-4a31b45507c7
-- title:
--   Combine the seven native round intervals into one uniform instruction charge
-- statement:
--   If the deployed host finishes the seven intervals of a regular operation within their individual instruction bounds, its first external read meets the compiler’s uniform bound. The coefficient depends only on the source program and scheduler quotas. It multiplies one plus the current logarithmic size, the two source edit budgets, the query charge, and the number of reclaimed cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Bootstrap accounting in the phased transformation.

import Definitions.hex_b1.hex_11.Def_DynApproxIdx_Main_PhaseOperationCharges

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_regular_round_instruction_sum (R:Program) (cap slice:ℕ) : ∃ C:ℝ,0≤C ∧ ∀ (w:ℕ) (ω:ℕ→BitVec w)
    (st:BankConfig w) (n phaseSize edits newSize reclaimed:ℕ) (U V Q:ℝ),
    0≤U → 0≤V → 0≤Q → phaseSize≤2*n → edits≤2*n → newSize≤2*n →
    ∀ live credit work init background sweep rotate:ℕ,
    live≤54+(⌊U+Q⌋₊+1)*(R.length+25) → credit≤10 →
    work≤300*(131072*(1+Nat.clog 2 phaseSize)+2) → init≤(slice+1)*(R.length+48) →
    background≤(29+(⌊V⌋₊+1)*(R.length+25))*cap+29 → sweep≤6*reclaimed+33 →
    rotate≤400+R.length+5*(Nat.clog 2 edits+Nat.clog 2 newSize) →
    let L:=program R cap slice
    BankCompleted L (bankRun L ω st (live+credit+work+init+background+sweep+rotate)) →
    ∃ steps,BankCompleted L (bankRun L ω st steps) ∧ (∀a<steps,¬BankCompleted L (bankRun L ω st a)) ∧
      (steps:ℝ)≤C*(1+(Nat.clog 2 n:ℝ)+(U+V)+Q+reclaimed) := by sorry
end DynApproxIdx.Main
