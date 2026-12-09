-- Prove2me | Theorems.hex_75.hex_4b.Thm_DynApproxIdx_Main_native_errata_terminal_binary_search
-- name    : DynApproxIdx.Main.native_errata_terminal_binary_search
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:47:23.545083+00:00
-- url     : https://prove2.me/theorems/754b3dde-7c53-5b10-9f48-562201ce961c
-- title:
--   Execute the exact binary-search probes used by a sorted terminal catalog
-- statement:
--   A native loop searches any requested subinterval of an immutable catalog with a supplied word-RAM comparison. Its result equals the terminal-prefix seek function. It never probes an out-of-range entry, uses logarithmically many probes, preserves selected caller data and external streams, and links at an arbitrary program counter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, binary searches for the two endpoints of a terminal prefix range.

import Definitions.hex_44.hex_2b.Def_DynApproxIdx_Main_NativeTerminalBisect

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeTerminalBisect

theorem native_errata_terminal_binary_search (σ bound size lo width:ℕ) (I:NatState→Prop) (hold:ℕ→Prop) (test:ℕ→Bool) (cmp:Cmd) (s:NatState)
    (stable:Stable I) (saved:∀j,hold j → untouchedRegister j)
    (oracle:Comparator (cap σ) bound size I hold test cmp) (valid:I s) (room:cmp.room)
    (fit:size<cap σ) (low:s.mem 60=lo) (widthReg:s.mem 61=width) (end_:lo+width ≤ size):
    let ans:=TerminalPrefixSearch.seek (Nat.clog 2 (width+1)) lo width test
    ∃n v,BEval (cap σ) (NativeTerminalBisect.seek cmp) s n v ∧ n ≤ 1+(bound+6)*ans.2.length ∧ ans.2.length ≤ Nat.clog 2 (width+1) ∧
      I v ∧ v.mem 60=ans.1 ∧ v.mem 61=0 ∧ v.input=s.input ∧ v.output=s.output ∧ (∀j,hold j → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((NativeTerminalBisect.seek cmp).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((NativeTerminalBisect.seek cmp).emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ ((NativeTerminalBisect.seek cmp).emit.size+2)*n ∧ (run P ω st j).pc=pc+(NativeTerminalBisect.seek cmp).emit.size ∧
          Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
