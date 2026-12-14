-- Prove2me | Theorems.hex_cd.hex_70.Thm_Renneson_Research_Modulus_Small_three_labels
-- name    : Renneson.Research.Modulus.Small.three_labels
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:59.888863+00:00
-- url     : https://prove2.me/theorems/cd703d09-ba1b-56e5-8048-195392b26b36
-- title:
--   No valid 3-element sets in $\mathbb Z/4\mathbb Z$ or $\mathbb Z/5\mathbb Z$ (kernel certificate)
-- statement:
--   An $n$-element set $X\subseteq\mathbb Z/N\mathbb Z$ is *valid* if the only multiset of $n$ elements of $X$ whose sum equals $\sigma(X)=\sum_{x\in X}x$ in $\mathbb Z/N\mathbb Z$ is $X$ itself.
--
--   **Acceptance and the anchored search.** For a modulus $N\ge1$ and a list $(x_0,\dots,x_j)$ of natural numbers below $N$ (the only lists tested here), the Boolean test `accepts` declares the list *acceptable modulo $N$* when, for every entry $a$, the residue of $x_0+\dots+x_j$ modulo $N$ is not the sum modulo $N$ of any multiset of $j+1$ entries drawn, with repetition, from the list with one occurrence of $a$ removed (the attainable residues are computed as bit masks, `layer`). For distinct entries this says precisely that $\{x_0,\dots,x_j\}\subseteq\mathbb Z/N\mathbb Z$ is valid, because a rival multiset of the same size must miss some element; a list with a repeated entry is never acceptable. The enumeration `anchored`, written $\mathcal A_k(N)$, lists all strictly increasing sequences $0=x_0<x_1<\dots<x_k\le N-1$ all of whose prefixes $(x_0,\dots,x_j)$, $1\le j\le k$, are acceptable modulo $N$; it appends one entry at a time and discards a candidate as soon as its prefix fails. Since subsets of valid sets are valid, $\mathcal A_k(N)$ consists exactly of the increasing listings of the valid $(k+1)$-subsets of $\mathbb Z/N\mathbb Z$ that contain $0$. Finally `emptyRange` with parameters $k,a,c$ is the Boolean assertion that $\mathcal A_k(N)$ is empty for every $N$ with $a\le N\le a+c-1$.
--
--   **Statement.** The certificate with $k=2$, $a=4$, $c=2$ evaluates to true, that is,
--   $$\mathcal A_2(4)=\mathcal A_2(5)=\varnothing .$$
--   Since translations preserve validity, equivalently: neither $\mathbb Z/4\mathbb Z$ nor $\mathbb Z/5\mathbb Z$ contains a valid $3$-element set. The proof is an exhaustive finite check: the Lean kernel evaluates the Boolean expression itself, running the whole enumeration in natural-number and list arithmetic.
--
--   Role: case $n=3$ of the lower bound $m(n)\ge 2^n-2^{\lfloor\log_2 n\rfloor}$ in Theorem 1.1 (and of the list of admissible orders in Theorem 1.2). A valid $n$-set always needs $M\ge 2^{n-1}$ (translate one element to $0$; the subsets of the other $n-1$ elements then have distinct sums, Section 1.2), and translating a valid set so that it contains $0$ places it in $\mathcal A_{n-1}(M)$. For $n=3$ and $M<8$ the certificate removes $M=4,5$, so $M\ge 6=2^3-2^1=m(3)$. The paper obtains the same small cases from its table of bases and lifts in Section 2.2; the formal proof uses this direct search instead.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.Small.three_labels` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalReduction/Certificates.lean#L14-L14

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace Research.Modulus.Small

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem three_labels : emptyRange 2 4 2 = true := by sorry
end Research.Modulus.Small

end Renneson
