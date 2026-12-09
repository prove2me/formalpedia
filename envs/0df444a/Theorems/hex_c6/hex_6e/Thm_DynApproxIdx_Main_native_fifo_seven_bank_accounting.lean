-- Prove2me | Theorems.hex_c6.hex_6e.Thm_DynApproxIdx_Main_native_fifo_seven_bank_accounting
-- name    : DynApproxIdx.Main.native_fifo_seven_bank_accounting
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:46:49.730495+00:00
-- url     : https://prove2.me/theorems/c66e2270-9f07-5ce1-a47f-2a8b774bb796
-- title:
--   Exact seven-bank accounting along every reached machine run
-- statement:
--   At every native tick of every reached operation, the complete sparse support is partitioned among exactly seven named banks. Whenever the FIFO represents a list of pending records, the total support is bounded by the three distinct source role counts, the deterministic snapshot support, and three words per pending record. The coefficient on each source role is one, even across arbitrary finite prefixes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Space accounting for the retirement-aware replay compiler.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_seven_bank_accounting (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (i : ℕ)
    (c : BankConfig w) (start:bankStart (program R cap slice) ω inp ops i=some c) (t : ℕ) :
    let d:=bankRun (program R cap slice) ω c t
    (∀b,7≤b → ∀a,d.cells (b,a)=0) ∧ d.cells.support.card=∑ b∈Finset.range 7,(bankKeys d b).card ∧
    ∀ (roles : ReplayRoles),roles.live≠roles.background → roles.live≠roles.retired → roles.background≠roles.retired →
    ∀ (head : ℕ) (pending : List (QueueSlot w)),(∀a,queueRead d.cells 4 a=if head≤a then (pending[a-head]?).getD default else default) →
    d.cells.support.card≤(bankKeys d roles.live.val).card+(bankKeys d roles.background.val).card+(bankKeys d roles.retired.val).card+
      (bankKeys d snapshotBank).card+3*pending.length := by sorry
end DynApproxIdx.Main
