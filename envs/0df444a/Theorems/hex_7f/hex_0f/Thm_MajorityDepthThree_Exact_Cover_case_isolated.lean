-- Prove2me | Theorems.hex_7f.hex_0f.Thm_MajorityDepthThree_Exact_Cover_case_isolated
-- name    : MajorityDepthThree.Exact.Cover.case_isolated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:52.762222+00:00
-- url     : https://prove2.me/theorems/7f0fcf89-3718-4dce-b6f8-dcffae114118
-- title:
--   Theorem 5.15: isolated variable case
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$ and that some variable $x\in V$ occurs in no clause of $F$; let $k$ be the number of 2-clauses of $F$.
--
--   Then
--
--   $$C_F\le b(k)\,p^{n}.$$
--
--   This is the isolated-variable case of Section 5.4 (with the inductive bound on $V\setminus\{x\}$).
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.15, Section 5.4

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_isolated {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (x : α) (hx : x ∈ V) (hiso : ∀ c ∈ F, x ∉ c.1) :
    coverValue (transversals V F) r q ≤ coverBudget (twoClauseCount F) * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
