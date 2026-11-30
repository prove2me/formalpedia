-- Prove2me | Theorems.hex_b5.hex_68.Thm_FourBlockIP_Lemma6_residue_class_convex_extensible
-- name    : FourBlockIP.Lemma6.residue_class_convex_extensible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:32:55.589226+00:00
-- url     : https://prove2.me/theorems/b568014e-9e63-5027-821a-d6534076a935
-- title:
--   On a residue class $y=r_0+Mv$, the term $h'(b-Cy)$ is convex extensible in $v$ (Koutecký–Lassota–Ligthart, background on Lemma 6)
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$, $p,M\in\mathbb Z_{\ge0}$, and assume the first hypothesis of Lemma 6: for every $r\in\mathbb Z^m$, every linear subspace $S\subseteq\mathbb R^m$ of dimension at most $p$ and every separable convex $\bar f:\mathbb R^{n+m}\to\mathbb R\cup\{\infty\}$ for which (8) is finite on $\mathbb Z^m$, the value function
--
--   $$h_r(z)=\min\{\bar f(x):[A,I]x=r+Mz,\ x\in\mathbb Z^{n+m}\}$$
--
--   is convex extensible on $\mathbb Z^m\cap S$.
--
--   Let $C\in\mathbb Z^{m\times p}$, $b\in\mathbb Z^m$ and a residue vector $r_0\in\mathbb Z^p$. Restricting the global variables to the residue class $y=r_0+Mv$, $v\in\mathbb Z^p$, we have:
--
--   1. the right-hand side of the second stage is $b-Cy=(b-Cr_0)+M\cdot(-Cv)$, that is,
--   $$h_{b-Cr_0}(-Cv)=\min\{\bar f(x):[A,I]x=b-C(r_0+Mv),\ x\in\mathbb Z^{n+m}\};$$
--   2. the function $v\mapsto h_{b-Cr_0}(-Cv)$ is convex extensible on all of $\mathbb Z^p$.
--
--   This is the step that lets the algorithm of Lemma 6 minimize $g(y)+h'(b-Cy)$ over each residue class with the fixed-dimension convex integer minimization of [VGZC20]: the arguments $-Cv$ range over the lattice points of the column space of $C$, which has dimension at most $p$.
--
--   **Formalization Note** The hypothesis is copied from hypothesis `h1` of the mission's `lemma_6`. Value functions, $[A,I]$, separable convex extensions, finiteness of (8) and convex extensibility are the published definitions `valueFn`, `augment`, `SepConvexExt`, `EverywhereFinite` and `ConvexExtensibleOn`. Item 1 writes the plain value function as `valueFn` with offset $b-C(r_0+Mv)$ and dilation $0$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), pp. 7–8, background on the algorithm behind Lemma 6 (Lemma 18 of [Lig26]): 'one guesses the residue vector r ∈ {0,1,...,M−1}^p for which there exists an optimal solution y that is of the form r+Mv for some v ∈ Z^p. Under such restriction, the argument of h′ lies exactly on a set that guarantees convex extensibility.'

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace FourBlockIP.Lemma6

open FourBlockIP.FPT

theorem residue_class_convex_extensible {m n p M : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h1 : ∀ (r : Fin m → ℤ) (S : Submodule ℝ (Fin m → ℝ)),
      Module.finrank ℝ S ≤ p → ∀ fbar : SepConvexExt (n + m),
        EverywhereFinite (augment A) fbar →
        ConvexExtensibleOn (valueFn (augment A) fbar r M) {z | castVec z ∈ S})
    (C : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ) (r0 : Fin p → ℤ)
    (fbar : SepConvexExt (n + m)) (hfin : EverywhereFinite (augment A) fbar) :
    (∀ v : Fin p → ℤ,
      valueFn (augment A) fbar (fun i => b i - ∑ j, C i j * r0 j) M
          (fun i => -∑ j, C i j * v j) =
        valueFn (augment A) fbar (fun i => b i - ∑ j, C i j * (r0 j + (M : ℤ) * v j)) 0 0) ∧
    ConvexExtensibleOn (fun v : Fin p → ℤ =>
      valueFn (augment A) fbar (fun i => b i - ∑ j, C i j * r0 j) M
        (fun i => -∑ j, C i j * v j)) Set.univ := by sorry

end FourBlockIP.Lemma6
