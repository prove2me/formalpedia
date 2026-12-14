-- Prove2me | Theorems.hex_c8.hex_68.Thm_CatalyticNC2_algorithm_correct
-- name    : CatalyticNC2.algorithm_correct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:48:13.219701+00:00
-- url     : https://prove2.me/theorems/c86849eb-0bd7-55c2-b1fe-cd4f994e4a20
-- title:
--   Correctness of the catalytic circuit-evaluation algorithm on abstract memory
-- statement:
--   This is the correctness of the algorithm of the main tradeoff theorem at the level of abstract memory: what it computes, that it restores everything, and how many input scans it makes. Machine resources are not part of this statement.
--
--   Let $I$ be a valid circuit-evaluation instance with circuit $C$, input $x$ and depth bound $D$. Let $b\ge1$ be the slab depth and let $L$ be a number of slabs with $D\le Lb$. Let the cyclic orders form a balanced system. Start from any memory in which every mask table of every interior bank depends only on the boundary states of its set of positions; buffers are arbitrary. Run the translator of slab $L$, where slab $0$ adds the round-$0$ gate bits into the first buffer and each slab above runs the call schedule on the matrix words of all gates. Then the memory changes in exactly two ways:
--
--   $$R_{L+1}\ \text{becomes}\ R_{L+1}+\bigl(\operatorname{val}(g)\bigr)_{g<|C|},\qquad\text{and the number of direct input scans grows by }(4b)^{L},$$
--
--   where $\operatorname{val}(g)$ is the true value of gate $g$ of the circuit on $x$. Every other buffer and every interior bank is left exactly as it was.
--
--   In particular the bit of the designated output gate is added into the top buffer, so reading that bit before and after one run yields the value of the instance, and a second run restores the buffer.
--
--   **Formalization Note** This statement assembles the synchronous unrolling, the slab unfolding, the matrix-product form of the stack evaluation, the pivot identity and the slab recursion. The source states the conclusion as part of the proof of Theorem 1; the count $(4b)^L$ is its number of recursive calls with $d=b+1$.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8 to 9, proof of Theorem 1 (correctness and call count of the recursive slab translators)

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

namespace CatalyticNC2

theorem algorithm_correct (I : Instance) (hI : I.Valid) (b L : ℕ) (hb : 1 ≤ b)
    (hL : I.depthBound ≤ L * b)
    (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
    (hord : IsBalancedSystem ord)
    (m : SlabMem (Cell I.gates.length b))
    (hm : ∀ (ℓ j : ℕ) (g : Fin I.gates.length) (B : Finset (Fin (2 ^ (b + 1) - 1))),
      LivesOn ((m.bank ℓ j).2 g B) B) :
    translate (b + 1) (fun _ => algOp I.gates I.input b ord)
        (roundVec I.gates I.input 0, 0) L m =
      { buf := Function.update m.buf (L + 1)
          (m.buf (L + 1) +
            ((fun g => if (I.gates.valueWithin I.input I.depthBound g.val).getD false
              then 1 else 0), 0))
        bank := m.bank
        calls := m.calls + (4 * b) ^ L } := by sorry

end CatalyticNC2
