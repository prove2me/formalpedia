-- Prove2me | Theorems.hex_51.hex_3e.Thm_MulticolourRamsey_geometric_lemma_finite_law
-- name    : MulticolourRamsey.geometric_lemma_finite_law
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T13:20:27.863417+00:00
-- url     : https://prove2.me/theorems/513efb01-2e0c-580f-82ed-276bced3b41a
-- title:
--   Lemma 3.1 — a geometric clustering bound for two independent finite draws
-- statement:
--   Let $r>0$ be the number of colours. A point $x$ in a finite probability space carries a real vector $v_i(x)$ for each colour $i$. The finite coordinate set may depend on $i$. Draw two points $x,y$ independently from the same law. Write $g_i(x,y)$ for the inner product of the two vectors in colour $i$.
--
--   There is a threshold $\lambda\ge-1$ and a colour $j$ for which the probability that $g_i(x,y)\ge-1$ for every $i$ and $g_j(x,y)\ge\lambda$ is at least $3^{-4r}\exp(-4r\sqrt r\sqrt{\lambda+1})$. The finite law is given by nonnegative weights of total mass one.
-- source:
--   Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba, Upper bounds for multicolour Ramsey numbers, arXiv:2410.17197v2 §3, Lemma 3.1. https://arxiv.org/html/2410.17197v2#S3. Finite coordinate types may depend on the colour. This formalization uses a finite telescoping bound in place of the improper tail integral.

import Mathlib
open scoped BigOperators
noncomputable section
open Classical

namespace MulticolourRamsey

theorem geometric_lemma_finite_law (r : ℕ) (hr : 0 < r)
    (X : Type*) [Fintype X] (D : Fin r → Type*) [∀ i, Fintype (D i)]
    (v : X → ∀ i, D i → ℝ) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : ∑ x, w x = 1) :
    let score (i : Fin r) (x y : X) : ℝ := ∑ k, v x i k * v y i k
    ∃ lam : ℝ, -1 ≤ lam ∧ ∃ j : Fin r,
      (1 / (3 : ℝ) ^ (4 * r)) *
        Real.exp (-(4 * (r : ℝ) * Real.sqrt r) * Real.sqrt (lam + 1)) ≤
        ∑ p ∈ Finset.univ.filter
          (fun p : X × X => (∀ i, -1 ≤ score i p.1 p.2) ∧ lam ≤ score j p.1 p.2),
          w p.1 * w p.2 := by sorry
end MulticolourRamsey
