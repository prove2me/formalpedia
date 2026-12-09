-- Prove2me | Theorems.hex_d5.hex_c4.Thm_DynApproxIdx_Main_native_errata_terminal_postings
-- name    : DynApproxIdx.Main.native_errata_terminal_postings
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:38:35.040679+00:00
-- url     : https://prove2.me/theorems/d5c454a0-070a-5388-9517-ea70eac64be2
-- title:
--   Build every one-sided anchor coordinate list in one linear native pass
-- statement:
--   Scanning the flattened immutable dictionary once builds all per-anchor terminal-coordinate arrays in order, even when an identifier occurs in several catalogs. Each list equals the formal one-sided positions function used in the two-sided error-budget index. The routine uses seven bounded commands per entry and preserves the source and all unrelated heap cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, the immutable per-budget terminal coordinates in the two-sided dictionary.

import Definitions.hex_72.hex_a4.Def_DynApproxIdx_Main_AnchorTerminalPostings

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.AnchorCartesianRows DynApproxIdx.Main.AnchorTerminalPostings DynApproxIdx.Main.IndexedErrata DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataDivergence

theorem native_errata_terminal_postings (entries:List Entry) (base origin side domain input σ:ℕ) (s:NatState)
    (start:prefixLists base origin side domain s (fun _=>[]))
    (disk:catalog s base input (entries.map Prod.fst)) (within:∀e∈entries,e.1<domain)
    (rb:s.mem 59=base) (ro:s.mem 49=origin) (rs:s.mem 40=side) (ri:s.mem 38=input) (size:s.mem 39=entries.length)
    (stop:entries.length<cap σ) (bb:base<cap σ) (bo:origin<cap σ) (bs:side<cap σ) (bd:domain ≤ cap σ) (bi:input<cap σ)
    (tabs:∀i<domain,handle origin i side<cap σ) (dis:∀i<domain,input≠handle origin i side) :
    ∃v,BEval (cap σ) ingest s (7*entries.length+2) v ∧
      prefixLists base origin side domain v (fun i=>positions i 0 entries) ∧ v.mem 42=entries.length ∧
      v.input=s.input ∧ v.output=s.output ∧ (∀j,j≠41 → j≠42 → j≠43 → j≠44 →
        AnchorTerminalPostings.outside base origin side domain j → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(ingest.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (ingest.emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ (ingest.emit.size+2)*(7*entries.length+2) ∧ (run P ω st j).pc=pc+ingest.emit.size ∧
          Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
