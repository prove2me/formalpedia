-- Prove2me | Theorems.hex_ac.hex_94.Thm_IDPDilation_prop11_value_midpoint_convex_primal
-- name    : IDPDilation.prop11_value_midpoint_convex_primal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:32:10.790834+00:00
-- url     : https://prove2.me/theorems/ac947274-1571-543e-90f9-c32908de6e13
-- title:
--   Integer midpoint convexity of dilated value functions for bounded primal treedepth (Proposition 11, primal case)
-- statement:
--   Let $d,\Delta\in\mathbb Z_{\ge0}$. There is a positive integer $M$ with the following property. Let $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ have primal treedepth at most $d$, let $r_0\in\mathbb Z^m$, and let $\bar f:\mathbb R^{n+m}\to\mathbb R\cup\{+\infty\}$ be separable convex such that the value function below is everywhere finite. Then the dilated value function
--
--   $$h(z)=\min\{\bar f(x)\ :\ [A,I]\,x=r_0+Mz,\ x\in\mathbb Z^{n+m}\},\qquad z\in\mathbb Z^m,$$
--
--   is integer midpoint convex:
--
--   $$2h(z)\le h(z-p)+h(z+p)\qquad\text{for all } z,p\in\mathbb Z^m .$$
--
--   This is the convexity hypothesis of Lemma 7 that the proof of Proposition 11 verifies for constraint matrices of bounded primal treedepth. It complements the dual treedepth case (`IDPDilation.prop11_value_midpoint_convex`).
--
--   **Formalization Note** Primal treedepth at most $d$ is `DualTDLe A.transpose d Finset.univ`. The value function is the platform's `valueFn (augment A) fbar r0 M`, where `augment A` $=[A,I]$, and its real part is taken after assuming everywhere finiteness.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), Proposition 11 and its proof, pp. 17–18: '[Lig26, Corollary 15] provides a number M′ = 2^{2^{Δ^{2^{O(d)}}}} for the matrices with primal treedepth at most d … The primal or dual treedepth of [A, I] is at most one greater … Since this class of matrices is closed under inverting columns, Lemma 4 shows that (5) is convex extensible on any line, which again implies that it is integer midpoint convex.' Uses Corollary 15 of K. Ligthart, arXiv 2606.30330.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

open FourBlockIP.FPT

theorem prop11_value_midpoint_convex_primal (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      DualTDLe A.transpose d Finset.univ →
      ∀ (r0 : Fin m → ℤ) (fbar : SepConvexExt (n + m)), EverywhereFinite (augment A) fbar →
        IntMidpointConvex (fun z => (valueFn (augment A) fbar r0 M z).toReal) := by sorry

end IDPDilation
