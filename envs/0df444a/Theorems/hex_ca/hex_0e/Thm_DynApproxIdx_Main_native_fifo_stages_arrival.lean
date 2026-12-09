-- Prove2me | Theorems.hex_ca.hex_0e.Thm_DynApproxIdx_Main_native_fifo_stages_arrival
-- name    : DynApproxIdx.Main.native_fifo_stages_arrival
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:36:46.760868+00:00
-- url     : https://prove2.me/theorems/ca0e8dc8-b144-560f-b21d-4c4cb963bc1e
-- title:
--   Physical edit logging, FIFO arrival and streaming live job setup
-- statement:
--   After the external operation header has been parsed, the fixed supervisor prepares exactly the words expected by the live source. Insertions and deletions install all seven words of the corresponding chronological edit leaf and append the same operation to the three-bank FIFO. Queries keep their arbitrarily long pattern on the external input stream. All cases take at most 40 banked instructions. Every intermediate state adds at most ten occupied bank cells and preserves the external input boundary until the live dispatcher is reached.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Actual online arrival implementation for the two-phase rebuilding FIFO supervisor.

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_stages_arrival (linked : LinkedProgramSpec) (R : Program) (cap initSteps : ℕ) :
    let L:=program R cap initSteps;let loc:=address R cap initSteps;
    ∀ (w : ℕ) (ω : ℕ→BitVec w) (c : BankConfig w) (o : Op) (n base count tail : ℕ),
      IngressParsed c o (loc .edit) (loc .query) → c.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength n o) →
      c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.two=BitVec.ofNat w 2 →
      c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
      c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w count →
      c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
      1 < 2^(w-1) → base+7*count+7 < 2^w → tail+1 < 2^w →
      (∀ i x,o=.ins i x → i≤n) → (∀ i,o=.del i → i<n) →
      let edited:=match o with | .qry _ _=>false | _=>true;
      let header:=match o with | .qry k pat=>[2+k.code,pat.length] | _=>o.words;
      let plan:=TextScan.ofOp n o;let words:=if edited then plan.length::TextScan.words plan else [];
      let cells:=words.zipIdx.foldl (fun (f : (ℕ×ℕ)→₀BitVec w) item=>
        f.update (snapshotBank,base+7*count+item.2) (BitVec.ofNat w item.1)) c.cells;
      let after:=match o with
        | .ins i x=>queueWrite cells queueBank tail ⟨0,BitVec.ofNat w i,BitVec.ofNat w x⟩
        | .del i=>queueWrite cells queueBank tail ⟨1,BitVec.ofNat w i,0⟩
        | .qry _ _=>cells;
      ∃ steps, steps ≤ 40 ∧ let d:=bankRun L ω c steps;
        d.cpu.pc=loc .runLive ∧ d.cells=after ∧ d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧
        d.cpu.coinPos=c.cpu.coinPos ∧ (∀ s : Config w,JobInput d (feed s o.words) header) ∧
        d.cpu.mem Reg.openCount=BitVec.ofNat w (count+edited.toNat) ∧ d.cpu.mem Reg.tail=BitVec.ofNat w (tail+edited.toNat) ∧
        (∀ i, i∉({Reg.tmp,Reg.ptr,Reg.rawLeft,Reg.headerLeft,Reg.openCount,Reg.tail,
           Reg.queueBase+4,Reg.queueBase+5,Reg.queueBase+6}:Finset ℕ) → d.cpu.mem i=c.cpu.mem i) ∧
        (∀ j ≤ steps, ¬ BankCompleted L (bankRun L ω c j)) ∧ ∀ j ≤ steps,
          (bankRun L ω c j).cells.support.card ≤ c.cells.support.card+10 := by sorry

end DynApproxIdx.Main
