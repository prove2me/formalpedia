-- Prove2me | Theorems.hex_bf.hex_8f.Thm_IDPDilation_corollary_13_base
-- name    : IDPDilation.corollary_13_base
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:54.965133+00:00
-- url     : https://prove2.me/theorems/bf8fbd37-8053-52af-a8d9-2b1e7ae503d9
-- title:
--   Corollary 13 base case: dual treedepth $0$ gives the IDP after a $1$-dilation
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have dual treedepth $0$, i.e. the dual graph of $A$ (rows as vertices, two rows adjacent when they share a column where both are nonzero) has treedepth $0$. Then for every $b\in\mathbb Z^m$ the polyhedron
--
--   $$1\cdot\{x\in\mathbb R^n_{\ge0}:Ax=b\}$$
--
--   has the integer decomposition property. So the class of matrices with dual treedepth $0$ has the IDP after a $1$-dilation.
--
--   This is the base case of the induction in the proof of Corollary 13 of Ligthart: 'For $d=0$, the choice $f(d)=1$ suffices.' A graph of treedepth $0$ is empty, so $A$ has no rows and the polyhedron is the nonnegative orthant.
--
--   **Formalization Note** Dual treedepth is the platform's recursive predicate `DualTDLe A d S` (empty set, disjoint split, or vertex deletion lowering the depth by one), applied to the full row set. The IDP is the platform predicate `HasIDP`, with the dilation factor written as the natural number $1$.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Corollary 13, p. 13: 'This follows from an inductive argument on d ... For d = 0, the choice f(d) = 1 suffices.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem corollary_13_base {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h : DualTDLe A 0 Finset.univ) (b : Fin m → ℤ) :
    HasIDP (((1 : ℕ) : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}) := by
  sorry

end IDPDilation
