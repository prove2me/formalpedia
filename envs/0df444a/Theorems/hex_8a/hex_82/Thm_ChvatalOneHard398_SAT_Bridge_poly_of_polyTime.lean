-- Prove2me | Theorems.hex_8a.hex_82.Thm_ChvatalOneHard398_SAT_Bridge_poly_of_polyTime
-- name    : ChvatalOneHard398.SAT.Bridge.poly_of_polyTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:06:48.372675+00:00
-- url     : https://prove2.me/theorems/8a823a4f-9eb9-5ee9-9ae4-f44f94400420
-- title:
--   From symbol-level polynomial time to the Boolean polynomial-time calculus
-- statement:
--   Let $e_a:\alpha\to\mathrm{Sym}^*$ and $e_b:\beta\to\mathrm{Sym}^*$ be encodings by words over $\mathrm{Sym}=\{0,1,2,3\}$ and let $f:\alpha\to\beta$. If $f$ is computable in polynomial time by a multi-stack Turing machine over the symbol alphabet (with arbitrary work alphabets), then the induced map $\mathrm{Coded}\,e_a\to\mathrm{Coded}\,e_b$ is polynomial-time in the Boolean calculus `Poly`:
--
--   $$\mathrm{PolyTime}\ e_a\ e_b\ f\ \Longrightarrow\ \mathrm{Poly}\big(a\mapsto f(a)\big).$$
--
--   This is the converse of `polyTime_of_poly`; it allows abstract polynomial-time subroutines (an oracle algorithm's next-step map, a solver, or the rounding algorithm of Lemma 25) to be used inside compositional polynomial-time constructions.
--
--   **Formalization Note.** The proof simulates an arbitrary bundled `TM2` machine by a machine over Boolean stacks.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf (auxiliary: oracle simulation in Theorem C and the abstract rounding map in Theorem 26)

import Mathlib
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge

namespace ChvatalOneHard398.SAT.Bridge
open OnlineCRS.Combine OAI.MetricKMedian.Binary.Automatic

theorem poly_of_polyTime {α β : Type} {ea : α → List Sym} {eb : β → List Sym} {f : α → β}
    (h : PolyTime ea eb f) : Poly (fun x : Coded ea => (⟨f x.val⟩ : Coded eb)) := by sorry

end ChvatalOneHard398.SAT.Bridge
