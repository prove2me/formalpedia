-- Prove2me | Theorems.hex_a8.hex_36.Thm_MajorityDepthThree_Exact_Cover_compatible_of_hits
-- name    : MajorityDepthThree.Exact.Cover.compatible_of_hits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:17:41.775905+00:00
-- url     : https://prove2.me/theorems/a836200d-23bb-55b0-9190-21b5442388b5
-- title:
--   Sufficient condition for compatibility of a transversal with a restriction
-- statement:
--   Let $F$ be a valid monotone CNF on $V$, $\rho$ a restriction with positive part $P$, negative part $N$ and extra clauses $E$, and $S\in\mathcal T(F)$ with $P\subseteq S$. Suppose that every clause of $F$ not met by $P$ contains a variable of $S$ outside $P\cup N$, and every extra clause of $\rho$ is satisfied by $S\setminus(P\cup N)$. Then $S$ is compatible with $\rho$ in the sense of Definition 5.6: $S\setminus\operatorname{supp}(\rho)$ belongs to the residual family $\mathcal T(F)_\rho$.
--
--   $$P\subseteq S,\ \ \text{(local hitting conditions)}\ \Longrightarrow\ S\ \text{compatible with}\ \rho.$$
--
--   This is the sufficient condition used in every coverage argument of Sections 5.6–5.10.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.13-14, Definition 5.6, Fact 5.11

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem compatible_of_hits {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (ρ : Restriction V) (S : Finset α)
    (hS : S ∈ transversals V F) (hpos : ρ.pos ⊆ S)
    (hcl : ∀ c ∈ F, Disjoint c.1 ρ.pos → ∃ x ∈ c.1, x ∈ S ∧ x ∉ ρ.support)
    (hext : ∀ c ∈ ρ.extra, c.Holds (S \ ρ.support)) :
    Compatible (transversals V F) ρ S := by sorry

end MajorityDepthThree.Exact.Cover
