-- Prove2me | Theorems.hex_ab.hex_00.Thm_IDPDilation_corollary_13
-- name    : IDPDilation.corollary_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:14.386728+00:00
-- url     : https://prove2.me/theorems/ab00c75f-8066-5ed1-8b8a-b19f3ff1fea3
-- title:
--   Matrices of bounded dual treedepth have the IDP after a dilation (Ligthart, Corollary 13)
-- statement:
--   For a matrix $A\in\mathbb Z^{m\times n}$, the dual graph $G_D(A)$ has the rows of $A$ as vertices, and two rows are adjacent when there is a column in which both are nonzero. The dual treedepth of $A$ is the treedepth of $G_D(A)$, characterized recursively: the empty graph has treedepth $0$; a graph that is the disjoint union of two nonempty parts with no edges between them has treedepth at most $d$ if both parts do; and if deleting a vertex leaves a graph of treedepth at most $d$, the graph has treedepth at most $d+1$.
--
--   **Corollary 13.** Let $d,\Delta\in\mathbb Z_{\ge0}$. Then there is a positive integer $M$ such that every matrix $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ (of any size) with dual treedepth at most $d$ has the integer decomposition property after an $M$-dilation: for every $b\in\mathbb Z^m$ the polyhedron
--
--   $$M\cdot\{x\in\mathbb R^n:\ Ax=b,\ x\ge0\}$$
--
--   has the IDP, i.e. for every $k\in\mathbb Z_{\ge0}$ each integral point of $k$ times this polyhedron is a sum of $k$ integral points of the polyhedron.
--
--   Together with Lemma 4 (Proposition 7 of [Lig26]) this shows that integer programs whose constraint matrix has bounded coefficients and bounded dual treedepth have periodically convex value functions. In the source it supplies the period for the class of bounded dual treedepth in Proposition 11 of the 4-block paper.
--
--   **Formalization Note** Dual treedepth at most $d$ is the platform definition `IDPDilation.DualTDLe A d Finset.univ` (definition `IDPDilation_DualTreedepth`), the recursive characterization of treedepth of the dual graph stated above. The IDP after an $M$-dilation is the platform's `IDPAfterDilation`. The source's bound $M=2^{O(\Delta)^{2^d}}$ is not part of the statement; the proof gives the explicit recursion $f(0)=1$, $f(d+1)=K\,\mathrm{lcm}\{1,\dots,K\}\,f(d)$ with $K=10\,(2\max(\Delta,1)+1)^{2^{d+1}-1}+1$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Corollary 13 (p. 13), proved by induction on the dual treedepth using Lemma 9 and the ℓ1-Graver complexity bound of Knop, Pilipczuk and Wrochna; used in the proof of Proposition 11 of Koutecký–Lassota–Ligthart, 4-Block Integer Programming is in FPT.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

open FourBlockIP.FPT

theorem corollary_13 (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      IDPDilation.DualTDLe S.2.2 d Finset.univ} M := by sorry

end IDPDilation
