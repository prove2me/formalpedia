-- Prove2me | Theorems.hex_61.hex_36.Thm_TransvCZAlmostGood_lemma_4_6
-- name    : TransvCZAlmostGood.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:20.456924+00:00
-- url     : https://prove2.me/theorems/61366e1c-0cf5-5342-9197-215796f1473f
-- title:
--   Lemma 4.6 — combinatorics of ϵ-closed sets in $[n]^3$
-- statement:
--   Let $\epsilon>0$ and let $M\subseteq[n]^3$ be $\epsilon$-closed. Then
--   1. every cross section of $M$ is $\epsilon$-closed in $[n]^2$;
--   2. the set of full lines $L(M)$ and $M'=M\setminus L(M)$ are $\epsilon$-closed, and so are their cross sections;
--   3. every sectional graph $G_j$ of full lines is $\epsilon$-closed in $[n]^2$;
--   4. $L_{\mathrm{cross}}(M)$, the set of intersection points of two full lines of $M$ in sparse position, is $2\epsilon$-closed, and $L_{\mathrm{cross}}(M)\cup L_{\mathrm{dense}}(M)$ is $3\epsilon$-closed.
--
--   Differences from the source:
--   - reading: ϵ (a small constant) → 0 < ϵ; reason: for ϵ ≤ 0 the only ϵ-closed set is the whole grid and the bounds ϵ^t/… are meaningless; the paper always takes ϵ small and positive
--   - reading: "intersection points of two lines in L_sparse(M)" → points on two distinct full lines of M that are not contained in L_dense(M); reason: a full line in sparse position can meet the dense hyperplanes, so "lines in L_sparse" means full lines not inside L_dense (proof, p. 25: "lines in sparse positions")
--   - encoding: L(M) as a set of points; cross sections and sectional graphs in [n]^2 → lineUnion M; crossSection j a M and sectionalGraph j M as subsets of Fin 2 → Fin n; reason: notation only
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Lemma 4.6, eqs. (4.60)–(4.68), pp. 24–25

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

/-- Lemma 4.6: combinatorics of an `ϵ`-closed set `M ⊆ [n]^3`. -/
theorem lemma_4_6 (n : ℕ) (ε : ℝ) (hε : 0 < ε) (M : Set (Fin 3 → Fin n)) (hM : EpsClosed ε M) :
    (∀ (j : Fin 3) (a : Fin n), EpsClosed ε (crossSection j a M)) ∧
    (EpsClosed ε (lineUnion M) ∧ EpsClosed ε (sparsePart M) ∧
      ∀ (j : Fin 3) (a : Fin n), EpsClosed ε (crossSection j a (lineUnion M)) ∧
        EpsClosed ε (crossSection j a (sparsePart M))) ∧
    (∀ j : Fin 3, EpsClosed ε (sectionalGraph j M)) ∧
    EpsClosed (2 * ε) (crossPart M) ∧ EpsClosed (3 * ε) (crossPart M ∪ densePart M) := by sorry

end TransvCZAlmostGood
