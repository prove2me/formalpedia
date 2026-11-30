-- Prove2me | Theorems.hex_a0.hex_c3.Thm_NetworkEquilibriumCLS_LinearNash_FlipEmbed_construction
-- name    : NetworkEquilibriumCLS.LinearNash.FlipEmbed.construction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:12.533999+00:00
-- url     : https://prove2.me/theorems/a0c36129-1338-5eec-8658-3fe3f20df12b
-- title:
--   A polynomial-time circuit computing the two-phase flip value
-- statement:
--   **The circuit computing the two-phase flip value** (Johnson, Papadimitriou & Yannakakis, *How easy is local search?*, JCSS 37 (1988), proof of Theorem 1, p.87: "constructing, for a given instance x of Q, a polynomial-size circuit with 2p(|x|)+2 inputs that computes c_Q(s,x) for all solutions s of x, with its outputs describing the answer in binary notation. This can be done since the algorithm for computing costs runs in polynomial time").
--
--   There are a polynomial-time instance map $f$ and a polynomial-time answer map $h$ with the following properties. For every LocalOpt instance, i.e. well-formed circuits $p,g$ with $n$ inputs and $n$ outputs each:
--   1. $f(\langle p\rangle\langle g\rangle)$ is the code of a feedback-free circuit $C$;
--   2. every circuit $C$ with that code has $2n+1$ inputs and, on every input $s$ of length $2n+1$, its binary output value equals the two-phase flip value
--   $$\sum_j 2^j\,C(s)_j\;=\;V_{n,P,G}(s),\qquad P(x)=\sum_j 2^j\,p(x)_j,\quad G=g;$$
--   3. for every string $x$ and every $t$ of length $2n+1$, $h$ maps the pair $(x,t)$ to the first $n$ bits of $t$.
--
--   Together with the core lemma `FlipEmbed.core`, this gives the reduction LocalOpt $\le$ Circuit-Flip.
--
--   **Formalization Note** Polynomial time is `CookPvsNP.PolyTimeComputable`. The pair $(x,t)$ is written over `Option (Bool ⊕ Bool)` as in `CardinalMatching.SearchReduces`. Item 2 quantifies over every circuit with the given code, so no separate injectivity of `encCircuit` is needed downstream.
-- source:
--   Johnson, Papadimitriou, Yannakakis, How easy is local search?, J. Comput. Syst. Sci. 37 (1988) 79-100, proof of Theorem 1, pp.86-87

import Mathlib
import Definitions.hex_39.hex_14.Def_NetworkEquilibriumCLS_LinearNash_FlipEmbedding
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

namespace NetworkEquilibriumCLS.LinearNash.FlipEmbed

open ConstrSOSP

theorem construction :
    ∃ (f : List Bool → List Bool) (h : List (Option (Bool ⊕ Bool)) → List Bool),
      CookPvsNP.PolyTimeComputable f ∧ CookPvsNP.PolyTimeComputable h ∧
      ∀ p g : Circuit, p.WF → g.WF → p.n = g.n →
        (∃ C : Circuit, FlipCircuitWF C ∧ f (encCircuit p ++ encCircuit g) = encCircuit C) ∧
          (∀ C : Circuit, f (encCircuit p ++ encCircuit g) = encCircuit C → C.n = 2 * p.n + 1 ∧
            ∀ s : List Bool, s.length = 2 * p.n + 1 →
              bitsVal (C.eval s) = V p.n (fun x => bitsVal (p.eval x)) g.eval s) ∧
          ∀ x t : List Bool, t.length = 2 * p.n + 1 →
            h (x.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)) = uL p.n t := by sorry

end NetworkEquilibriumCLS.LinearNash.FlipEmbed
