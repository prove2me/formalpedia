-- Prove2me | Theorems.hex_98.hex_ea.Thm_AgnosticTNS_Aux_CCK_cc_complete_graph
-- name    : AgnosticTNS.Aux.CCK.cc_complete_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:54:23.774392+00:00
-- url     : https://prove2.me/theorems/98eaf1a8-f9a2-587a-970f-33e44b242e07
-- title:
--   Contraction complexity of the complete graph is $\Theta(n^2)$
-- statement:
--   Let $K_n$ be the complete graph on $[n]$ and let $\mathrm{cc}(G)$ be the contraction complexity of Definition 5.4: the minimum, over all contraction sequences of $G$, of the largest degree $|\mathrm{cut}_G(A\cup B)|$ of a vertex created by a contraction. For every $n\ge4$,
--
--   $$
--   \Bigl\lceil \tfrac n3\Bigr\rceil^{2}\ \le\ \mathrm{cc}(K_n)\ \le\ \Bigl\lfloor\tfrac{n^2}{4}\Bigr\rfloor ,
--   $$
--
--   so $\mathrm{cc}(K_n)=\Theta(n^2)$.
--
--   The upper bound holds because a current vertex corresponding to $S\subseteq V$ has degree $|S|(n-|S|)\le n^2/4$. The lower bound comes from the first contraction that creates a set of size at least $n/3$: both of its parts are smaller than $n/3$, so the new set has size between $n/3$ and $2n/3$, and its degree is $\Omega(n^2)$. Together with $\mathrm{lc}_{2,2}(K_n)=n$ this shows that the contraction-complexity bound on learning complexity can be far from tight.
--
--   **Formalization Note** $\lceil n/3\rceil$ is written `(n + 2) / 3` in natural-number division and $\lfloor n^2/4\rfloor$ as `n ^ 2 / 4`. `cc` is an `sInf`, so the proof also exhibits a contraction sequence of $K_n$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.14, paragraph after Eq. (5.37) (cc(K_n) = Θ(n²)), p.46

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.CCK

theorem cc_complete_graph (n : ℕ) (hn : 4 ≤ n) :
    ((n + 2) / 3) ^ 2 ≤ cc (⊤ : SimpleGraph (Fin n)) ∧ cc (⊤ : SimpleGraph (Fin n)) ≤ n ^ 2 / 4 := by sorry

end AgnosticTNS.Aux.CCK
