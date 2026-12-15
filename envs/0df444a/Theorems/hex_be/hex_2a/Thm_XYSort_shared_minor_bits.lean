-- Prove2me | Theorems.hex_be.hex_2a.Thm_XYSort_shared_minor_bits
-- name    : XYSort.shared_minor_bits
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T21:36:20.817416+00:00
-- url     : https://prove2.me/theorems/be2ae32a-62f7-5d07-bd3e-7dd6af0ded41
-- title:
--   Shared pivot denominators and total minor bit length for $X+Y$
-- statement:
--   Let $P$ be an invertible integer matrix of order $k$. Suppose the blocks $F_i$ have $q_i$ columns and are of the form $R_i+G_iP^{-1}E_i$, with integer matrices $R_i,G_i,E_i$. Assume that $G_iP^{-1}E_j=0$ whenever $i$ precedes $j$ in the block order. Suppose all integer entries have magnitude at most $n^b$ and $k+\sum_i q_i\le n^w$, where $n\ge 2$.
--
--   Let $D_i$ be the ratio of the largest to the smallest absolute value of a nonzero square minor of $F_i$. Include the empty minor, of determinant $1$. For $\ell=\lceil\log_2(2n)\rceil$ and $s$ blocks, prove
--
--   $$\sum_i\big(\ell+\lceil\log_2 D_i\rceil\big)\le\big(2s+(w+b)(k+\sum_i q_i)\big)\ell.$$
--
--   In the application the $G_i$ are the restricted comparison rows and $E_i$ select the pivot coordinates. Causality gives the zero condition. With no pivot columns one can take $k=0$.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 12–13, Section 5.5, the determinant estimate in Claim 5.5, stated for blocks with a common pivot matrix.

import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Matrix Finset

theorem XYSort.shared_minor_bits {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m q : ι → ℕ} (F : ∀ i, Fin (m i) → Fin (q i) → ℝ)
    {n b w : ℕ} (hn : 2 ≤ n) (size : Fintype.card κ + ∑ i, q i ≤ n^w)
    (P : Matrix κ κ ℤ) (unit : IsUnit (P.map (Int.cast : ℤ → ℝ)))
    (label : ι → ℕ) (unique : Function.Injective label)
    (G : ∀ i, Fin (m i) → κ → ℤ) (E : ∀ i, Fin (q i) → κ → ℤ)
    (R : ∀ i, Fin (m i) → Fin (q i) → ℤ)
    (bp : ∀ i j, (P i j).natAbs ≤ n^b)
    (bg : ∀ i j a, (G i j a).natAbs ≤ n^b)
    (be : ∀ i k a, (E i k a).natAbs ≤ n^b)
    (br : ∀ i j k, (R i j k).natAbs ≤ n^b) :
    let C := fun (g e : κ → ℤ) =>
      ∑ j, (∑ t, (g t:ℝ) * (P.map (Int.cast : ℤ → ℝ))⁻¹ t j) * (e j:ℝ)
    (∀ i j k, F i j k = (R i j k:ℝ) + C (G i j) (E i k)) →
    (∀ i h, label i < label h → ∀ j k, C (G i j) (E h k) = 0) →
    let V := fun i => insert (1:ℝ)
      (((range (q i + 1)).biUnion fun r =>
        (univ : Finset ((Fin r ↪ Fin (m i)) × (Fin r ↪ Fin (q i)))).image fun e =>
          |(Matrix.of (fun x y => F i (e.1 x) (e.2 y))).det|).filter (fun x => 0 < x))
    let D := fun i => (V i).max' ⟨1, mem_insert_self ..⟩ / (V i).min' ⟨1, mem_insert_self ..⟩
    (∑ i, (Nat.clog 2 (2*n) + Nat.clog 2 ⌈D i⌉₊)) ≤
      (2*Fintype.card ι + (w+b)*(Fintype.card κ + ∑ i, q i))*Nat.clog 2 (2*n) := by sorry
