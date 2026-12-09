-- Prove2me | Theorems.hex_67.hex_0b.Thm_DynApproxIdx_Main_native_fifo_boundary_bank_budgets
-- name    : DynApproxIdx.Main.native_fifo_boundary_bank_budgets
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:21:56.079491+00:00
-- url     : https://prove2.me/theorems/670b3a4e-82d2-5875-9b6f-3640c8a04101
-- title:
--   Charge the three bystander-bank sets at an external input boundary
-- statement:
--   Immediately after an operation is supplied, the two active source banks each occupy at most their own source-space allowance. Excluding either source bank leaves the other source charged once plus the exact retired and snapshot banks and three words per queued edit. Excluding the snapshot bank leaves both source allowances, the retired bank, and the same FIFO cost. A partial initializer and a completed background transcript obey the same bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Online execution of a live operation in phase replay.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage
import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_boundary_bank_budgets (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ)
    (last i:ℕ) (o:Op) (got:σ[i]?=some o) {w:ℕ} (ω v:ℕ→BitVec w) (prev:BankConfig w) (S T:ℝ) :
    let op:=i+1;let L:=program R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let s:=prefixSize k σ A.start;let t:=prefixSize k σ B.start;let p:=onlineReplay k cap σ i
    let f:=bankFeed prev o.words;let a:=p.1.roles.live;let b:=p.1.roles.background;let r:=p.1.roles.retired
    LaneBoundary R cap slice k σ last i v prev → bankStart L ω [k] (σ.map Op.words) op=some f →
    SourceJobCells R (laneWords A.tag v) k s A.history S → SourceJobCells R (laneWords B.tag v) k t B.history T →
    let slots:=3*p.1.queue.edits.length;let old:=(bankKeys f r.val).card;let snap:=(bankKeys f snapshotBank).card
    (bankKeys f a.val).card≤⌊S⌋₊ ∧ (bankKeys f b.val).card≤⌊T⌋₊ ∧
    otherBankCells f a.val≤⌊T⌋₊+old+snap+slots ∧ otherBankCells f b.val≤⌊S⌋₊+old+snap+slots ∧
    otherBankCells f snapshotBank≤⌊S⌋₊+⌊T⌋₊+old+slots := by sorry
end DynApproxIdx.Main
