-- Prove2me | Theorems.hex_60.hex_25.Thm_MajorityDepthThree_Exact_Cover_case_S4_triangle
-- name    : MajorityDepthThree.Exact.Cover.case_S4_triangle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:17:54.309775+00:00
-- url     : https://prove2.me/theorems/602584a4-3e14-5e16-b452-961c020f9787
-- title:
--   Theorem 5.15 (S4): triangle of three pairs
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$, $F$ is reduced, $F$ contains $(ab),(bc),(ac)$ with $a,b,c$ distinct, and every 2-clause of $F$ meeting $\{a,b,c\}$ is contained in $\{a,b,c\}$.
--
--   Then
--
--   $$C_F\le c_3\,p^{n}.$$
--
--   Section 5.6.3.2 (triangle of three pairs).
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.17, Section 5.6.3.2

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_S4_triangle {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({a, c} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ e ∈ F, e.1.card = 2 → (a ∈ e.1 ∨ b ∈ e.1 ∨ c ∈ e.1) →
      e.1 ⊆ ({a, b, c} : Finset α)) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
