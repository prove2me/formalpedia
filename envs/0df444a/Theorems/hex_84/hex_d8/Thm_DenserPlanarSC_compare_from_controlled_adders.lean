-- Prove2me | Theorems.hex_84.hex_d8.Thm_DenserPlanarSC_compare_from_controlled_adders
-- name    : DenserPlanarSC.compare_from_controlled_adders
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:26:11.025861+00:00
-- url     : https://prove2.me/theorems/84d856d8-d6c0-5ca3-98cb-bf9d5ded2b8f
-- title:
--   Constant comparison from controlled additions of at most the input width
-- statement:
--   Comparison with a classical constant $c$ acts by $(x,z)\mapsto(x,z\oplus [x<c])$ on an $n$-bit little-endian word and a final target bit.
--
--   Fix natural numbers $n,a,e$ and a real $B\ge 0$. Suppose that for every $i\le n$ and every classical constant $1\le y<2^i$, the controlled addition
--   $$(u,b)\mapsto ((u+by)\bmod 2^i,b)$$
--   on an $i$-bit word and a final control bit admits a circuit with $a$ clean and $e$ dirty ancillae and at most $B$ Toffolis. Prove that for every $1\le c<2^n$, comparison admits a circuit with the same $a$ clean and $e$ dirty ancillae and at most $2B$ Toffolis.
--
--   All circuits must work on every input, with little-endian words. Clean ancillae begin and end at zero. Dirty ancillae must be restored for every initial assignment. Allowed gates are NOT, CNOT, Toffoli and measurement-based AND uncomputation with its exact AND precondition. Only Toffolis count.
-- source:
--   Auxiliary problem for Low et al., A Denser Planar Surface Code, arXiv:2605.30455v1, Appendix E.1, Lemma 9, p. 89.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

theorem compare_from_controlled_adders (n a e : ℕ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ i y : ℕ, i ≤ n → 1 ≤ y → y < 2 ^ i →
      Realizable (i + 1) a e (fun _ => True) (ctrlAddConstMap i y)
        (fun t => (t : ℝ) ≤ B)) :
    ∀ c : ℕ, 1 ≤ c → c < 2 ^ n →
      Realizable (n + 1) a e (fun _ => True) (compareMap n c)
        (fun t => (t : ℝ) ≤ 2 * B) := by sorry

end DenserPlanarSC
