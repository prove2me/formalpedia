-- Prove2me | Theorems.hex_b0.hex_dd.Thm_CatalyticNC2_algorithm_trace_correct
-- name    : CatalyticNC2.algorithm_trace_correct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:03:40.596114+00:00
-- url     : https://prove2.me/theorems/b0ddbcff-11a3-5167-a11d-38891f26781b
-- title:
--   Correctness of the catalytic circuit-evaluation algorithm run as one sequence of operations
-- statement:
--   This is the correctness of the abstract algorithm in the form a loop-only program executes: as one flat sequence of primitive memory operations instead of a recursion.
--
--   Let $I$ be a valid circuit-evaluation instance with circuit $C$, input $x$ and depth bound $D$, let $b\ge1$ be the slab depth and $L$ a number of slabs with $D\le Lb$, and let the cyclic orders form a balanced system. Start from any memory in which every mask table of every interior bank depends only on the boundary states of its set of positions. Perform, in order, the primitive operations of the sequence of slab $L$ (the direct scans and the additions made before and after each source call, at every slab and level). Then the memory changes in exactly two ways:
--
--   $$R_{L+1}\ \text{becomes}\ R_{L+1}+\bigl(\operatorname{val}(g)\bigr)_{g<|C|},\qquad\text{and the number of direct input scans grows by }(4b)^{L},$$
--
--   where $\operatorname{val}(g)$ is the true value of gate $g$. Every other buffer and every interior bank is left as it was.
--
--   A program can therefore run the algorithm with a single position counter, decoding each position into a primitive operation, and needs no recursion stack beyond that counter.
--
--   **Formalization Note** The statement has the same hypotheses and conclusion as the recursive form `CatalyticNC2.algorithm_correct`; only the way the run is described differs.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8 to 9, proof of Theorem 1 (the recursive slab translators, run with only a step counter kept across calls)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace

namespace CatalyticNC2

theorem algorithm_trace_correct (I : Instance) (hI : I.Valid) (b L : ℕ) (hb : 1 ≤ b)
    (hL : I.depthBound ≤ L * b)
    (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
    (hord : IsBalancedSystem ord)
    (m : SlabMem (Cell I.gates.length b))
    (hm : ∀ (ℓ j : ℕ) (g : Fin I.gates.length) (B : Finset (Fin (2 ^ (b + 1) - 1))),
      LivesOn ((m.bank ℓ j).2 g B) B) :
    (slabTrace (b + 1) L).foldl
        (fun m p => applyPrim (b + 1) (fun _ => algOp I.gates I.input b ord)
          (roundVec I.gates I.input 0, 0) p m) m =
      { buf := Function.update m.buf (L + 1)
          (m.buf (L + 1) +
            ((fun g => if (I.gates.valueWithin I.input I.depthBound g.val).getD false
              then 1 else 0), 0))
        bank := m.bank
        calls := m.calls + (4 * b) ^ L } := by sorry

end CatalyticNC2
