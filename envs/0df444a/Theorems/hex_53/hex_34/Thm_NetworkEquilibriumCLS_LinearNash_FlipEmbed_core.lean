-- Prove2me | Theorems.hex_53.hex_34.Thm_NetworkEquilibriumCLS_LinearNash_FlipEmbed_core
-- name    : NetworkEquilibriumCLS.LinearNash.FlipEmbed.core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:58.521173+00:00
-- url     : https://prove2.me/theorems/5334bb60-a8ea-41d0-979b-b9490767eb91
-- title:
--   Local maxima of the two-phase flip value encode LocalOpt solutions
-- statement:
--   **Local maxima of the two-phase flip value encode LocalOpt solutions** (correctness of the intermediate problem in Johnson, Papadimitriou & Yannakakis, *How easy is local search?*, JCSS 37 (1988), proof of Theorem 1, p.87: "the set of local optima being precisely those solutions … for which u was locally optimal").
--
--   Let $n\in\mathbb N$, let $P$ be a potential on bit strings with $P(x)<2^n$ for all $x$, and let $G$ be a map sending every bit string to a string of length $n$. Let $V$ be the two-phase flip value of `FlipEmbedding` (a state $s=u\,w\,f$ has length $2n+1$). If $s$ has length $2n+1$ and no single bit flip increases $V$,
--   $$V(s^{\oplus j})\le V(s)\qquad(j=0,\dots,2n),$$
--   then the $u$-part of $s$ is a local optimum of the LocalOpt instance $(P,G)$:
--   $$P(u)\ \le\ P(G(u)).$$
--
--   This is the combinatorial core of the reduction from LocalOpt to Circuit-Flip: the circuit built from $(p,g)$ computes $V$, so every locally optimal circuit input yields a LocalOpt solution by reading off its first $n$ bits.
--
--   **Formalization Note** $s^{\oplus j}$ is `flipBit s j`; the $u$-part is `uL n s`.
-- source:
--   Johnson, Papadimitriou, Yannakakis, How easy is local search?, J. Comput. Syst. Sci. 37 (1988) 79-100, proof of Theorem 1, pp.86-87

import Mathlib
import Definitions.hex_39.hex_14.Def_NetworkEquilibriumCLS_LinearNash_FlipEmbedding

namespace NetworkEquilibriumCLS.LinearNash.FlipEmbed

theorem core {n : ℕ} {P : List Bool → ℕ} {G : List Bool → List Bool}
    (hP : ∀ x, P x < 2 ^ n) (hG : ∀ x, (G x).length = n) (s : List Bool)
    (hs : s.length = 2 * n + 1) (hopt : ∀ j < 2 * n + 1, V n P G (flipBit s j) ≤ V n P G s) :
    P (uL n s) ≤ P (G (uL n s)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FlipEmbed
