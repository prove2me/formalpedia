-- Prove2me | Theorems.hex_a9.hex_d9.Thm_APSCounting893_Main_finite_homotopy_product_degree
-- name    : APSCounting893.Main.finite_homotopy_product_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:08:17.463329+00:00
-- url     : https://prove2.me/theorems/a9d96850-2af2-5dc1-868d-eeee60c99d38
-- title:
--   Explicit degree bound for the complete finite homotopy product
-- statement:
--   Let $d_0,\ldots,d_N$ be positive integers and let $D=\prod_{i=0}^N d_i$. Suppose a base polynomial $b$ has degree at most one and every factor $f_{j,t}$ has degree at most $K$, with $0\le j<N$ and $0\le t<\prod_{i=0}^j d_i$. Form the actual finite polynomial
--   $$\Psi=b^{\prod_{k=1}^N d_k}\prod_{j=0}^{N-1}
--   \left(\prod_{t<\prod_{i=0}^{j}d_i}f_{j,t}\right)^{\prod_{k=j+2}^N d_k}.$$
--   Then
--   $$\deg\Psi\le D+ND^2K.$$
--
--   This computable finite bound controls the untruncated product before coefficient extraction and final truncation. Taking $K=Md+1$ applies it to the actual homotopy factors evaluated at degree-$M$ root truncations.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, proof of Lemma 5.12, printed p. 40 (PDF p. 42), bounding the polynomial degree of the finite homotopy product before interpolation in t and final truncation. The displayed estimate is an explicit degree-inequality consequence for that same product; root truncations are constructed in Lemma 5.11, printed pp. 38–39 (PDF pp. 40–41). https://arxiv.org/pdf/2602.17904. Supports the coefficient construction used in STOC 2027 submission #893 Theorem 6.4.

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main
open APSCounting893.Main

theorem APSCounting893.Main.finite_homotopy_product_degree {R : Type} [CommRing R]
    (d : ℕ → ℕ) (N K : ℕ) (b : Polynomial R)
    (f : (j : ℕ) → Fin (∏ i : Fin (j+1),d i.val) → Polynomial R)
    (hPositive : ∀ k,k ≤ N → 0 < d k)
    (hBase : b.natDegree ≤ 1)
    (hFactor : ∀ j,j < N → ∀ t,(f j t).natDegree ≤ K) :
    let D : ℕ:=∏ i : Fin (N+1),d i.val
    (b^(∏ k∈Finset.range N,d (k+1))*
      ∏ j∈Finset.range N,
        (∏ t : Fin (∏ i : Fin (j+1),d i.val),f j t)^
          (∏ k∈Finset.Ico (j+2) (N+1),d k)).natDegree ≤
        D+N*(D^2*K) := by sorry
