-- Prove2me | Theorems.hex_b4.hex_74.Thm_MSTCuts2027_Parallel_Impl_elim_spec
-- name    : MSTCuts2027.Parallel.Impl.elim_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:14:40.81301+00:00
-- url     : https://prove2.me/theorems/b4746e72-b757-5850-9049-984698b6d858
-- title:
--   Algorithm 1 (EliminateTriangle) as a machine procedure: effect and footprint
-- statement:
--   Let $x,u,v<n$ be vertices, let $p$ be the address of a cut stored as a Boolean array of $n$ word cells (with $p+n$ at most the word size), and let $d$ be a destination address. Started on a ready memory $\sigma$, the procedure EliminateTriangle (Algorithm 1) with arguments $(x,u,v,p,d)$ halts after exactly $2$ units of work and depth. It reads only the two cells $p+x$ and $p+u$, writes only the cell $d$, and stores there
--
--   $$\begin{cases} v & \text{if } \sigma(p+x)=0 \iff \sigma(p+u)=0,\\ u & \text{otherwise,}\end{cases}$$
--
--   that is, the endpoint of the pair that the cut does not keep on the side of $x$ (the edge $(x,a)$ eliminated from the triangle $u,v,x$).
--
--   This is the operational half of Lemma 5; the combinatorial half follows from Lemma 4.
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Algorithm 1 (printed p. 6) and Lemma 5; procedure elimBody of Appendix E

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem elim_spec : ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x u v p dest : ℕ),
    IsReady n σ → x < n → u < n → v < n → p + n ≤ wordBound n → dest ≤ wordBound n →
    ∃ o, Halts (machine P) algorithms Prog.pElim
        [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)] σ o ∧
      o.store = { σ with mem := Function.update σ.mem dest (if (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0) then (v : ℤ) else (u : ℤ)) } ∧
      o.reads ⊆ {Loc.word (p + x), Loc.word (p + u)} ∧ o.writes = {Loc.word dest} ∧
      o.work = 2 ∧ o.depth = 2 := by sorry

end MSTCuts2027.Parallel.Impl
