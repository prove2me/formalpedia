-- Prove2me | Theorems.hex_5d.hex_90.Thm_DynApproxIdx_Main_native_ordered_signature_lookup
-- name    : DynApproxIdx.Main.native_ordered_signature_lookup
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:27:00.209345+00:00
-- url     : https://prove2.me/theorems/5d9042ea-4de6-5382-b2c9-ade2c2a1d5e1
-- title:
--   Native lower-bound and exact-name searches in the persistent signature table
-- statement:
--   A fixed native word-RAM loop finds the rank and optional identifier of a three-word signature key in a represented balanced name table in time linear in its height. Raw key fields are stored separately and compared by an order-preserving radix expression. The routine preserves the physical tree, input, output and coin cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, signature naming, recompression and bounded-key dictionary access.

import Definitions.hex_e6.hex_78.Def_DynApproxIdx_Main_NativeOrderedLookup

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeOrderedLookup DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_ordered_signature_lookup (h : ℕ) (t : Node) (g : Good orderOps h t) (B σ w : ℕ) (k : Key)
    (rk : below B k) (safe : B^3 < cap σ) (bf : B < cap σ) (s : NatState)
    (p : ℕ) (heap : stored B (cap σ) s.mem p (layout t))
    (pr : s.mem 0=p) (base : s.mem 1=B) (query : s.mem 2=number B k) (fit : t.count+1 < cap σ)
    (wide : (8*(command.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (P : Program) (ω : ℕ → BitVec w) (pc : ℕ) (c : Config w)
    (entry : c.pc=pc) (code : At P pc (command.emit.code pc)) (start : Matches s (view c)) :
    ∃ steps, steps ≤ (command.emit.size+2)*(12*(2*h+1)+3) ∧
      let out := run P ω c steps
      out.pc=pc+command.emit.size ∧ (out.mem 3).toNat=(search k t).rank ∧ (out.mem 4).toNat=nameWord (search k t).found ∧
      out.input=c.input ∧ out.output=c.output ∧
      (∀ j, Outside 64 j → j≠0 → j≠3 → j≠4 → j≠5 → out.mem j=c.mem j) ∧
      (∀ i, i<steps → ¬ IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps, (run P ω c i).coinPos=c.coinPos := by sorry
end DynApproxIdx.Main
