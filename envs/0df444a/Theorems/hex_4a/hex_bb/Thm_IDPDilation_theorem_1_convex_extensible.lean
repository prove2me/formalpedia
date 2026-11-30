-- Prove2me | Theorems.hex_4a.hex_bb.Thm_IDPDilation_theorem_1_convex_extensible
-- name    : IDPDilation.theorem_1_convex_extensible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:22:20.048084+00:00
-- url     : https://prove2.me/theorems/4abb85fc-08e5-48ea-901c-0557509aa202
-- title:
--   Value functions of separable convex integer programs are periodically convex (Ligthart, Theorem 1)
-- statement:
--   Let $m,\Delta\in\mathbb Z_{\ge0}$. There is a positive integer $M$, depending only on $m$ and $\Delta$, with the following property. Let $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ be any integer matrix with $m$ rows (and any number $n$ of columns), let $f(x)=\sum_{j=1}^nf_j(x_j)$ be separable convex with $f_j:\mathbb R\to\mathbb R\cup\{+\infty\}$, and let $r\in\mathbb Z^m$. Then the value function
--
--   $$h(z)=\inf\{f(x):Ax=r+Mz,\ x\in\mathbb Z^n\},\qquad z\in\mathbb Z^m,$$
--
--   is convex extensible: there is a function $F:\mathbb R^m\to\overline{\mathbb R}$ with convex epigraph such that
--
--   $$F(z)=h(z)\qquad\text{for all }z\in\mathbb Z^m .$$
--
--   In other words, the value function $b\mapsto\min\{f(x):Ax=b,\ x\in\mathbb Z^n\}$ is convex on every residue class $r+M\mathbb Z^m$, with a period $M$ that does not depend on $n$, $A$, $f$ or $r$. This is the structural result behind the algorithms for 4-block and related integer programs: on each residue class modulo $M$ the integer program in the right-hand side behaves like a convex program.
--
--   **Formalization Note** Convex extensibility uses the platform's `ConvexExtensibleOnExt` (an extended-real function with convex epigraph agreeing with $h$ on the lattice; $h$ takes values in $\overline{\mathbb R}$, with $+\infty$ for infeasible and $-\infty$ for unbounded right-hand sides). The period obtained is $M=2^\ell N$ with $N=K\,\mathrm{lcm}\{1,\dots,K\}$, $K=(2(4m+1)\max(\Delta,1)+1)^m$ (Lemma 8) and $\ell=(2mB+1)^m$, $B=(2G+1)^mG$, $G=(2m\max(\Delta,1)+1)^m$; this is larger than the source's $2^{O((\sqrt m\Delta)^m)}$, and the bound on $M$ is not part of the statement.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Theorem 1 (p. 4; proved p. 19 from Lemma 8 and Lemma 17 with d = m and the Graver bound G = O(mΔ)^m).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem theorem_1_convex_extensible (m Δ : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ {n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ),
        ConvexExtensibleOnExt (valueFn A f r M) Set.univ := by sorry

end IDPDilation
