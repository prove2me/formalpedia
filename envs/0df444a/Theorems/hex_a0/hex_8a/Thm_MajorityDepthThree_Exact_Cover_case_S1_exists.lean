-- Prove2me | Theorems.hex_a0.hex_8a.Thm_MajorityDepthThree_Exact_Cover_case_S1_exists
-- name    : MajorityDepthThree.Exact.Cover.case_S1_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:30.291894+00:00
-- url     : https://prove2.me/theorems/a08af07e-0baa-5d8c-9ef1-fc0e509a2c84
-- title:
--   Theorem 5.15 (S1): the $\exists$ configuration
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$, every clause of $F$ has exactly three variables, no two distinct clauses share two variables, every variable lies in at most two clauses, and $F$ contains $(abc),(ade),(bfg),(chi)$ with nine distinct variables.
--
--   Then
--
--   $$C_F\le p^{n}.$$
--
--   Section 5.8 ($\exists$ configuration; nineteen restrictions $\rho_{A,K}$).
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, pp.22-24, Section 5.8

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_S1_exists {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3)
    (hpair : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → (e.1 ∩ e'.1).card ≤ 1)
    (hdeg : ∀ x : α, (F.filter (fun e => x ∈ e.1)).card ≤ 2)
    (a b c d e f g h i : α) (hdist : [a, b, c, d, e, f, g, h, i].Nodup)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({a, d, e} : Finset α), (∅ : Finset α)) ∈ F)
    (h3' : (({b, f, g} : Finset α), (∅ : Finset α)) ∈ F)
    (h4 : (({c, h, i} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
