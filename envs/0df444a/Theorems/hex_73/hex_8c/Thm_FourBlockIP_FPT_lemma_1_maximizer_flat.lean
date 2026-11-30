-- Prove2me | Theorems.hex_73.hex_8c.Thm_FourBlockIP_FPT_lemma_1_maximizer_flat
-- name    : FourBlockIP.FPT.lemma_1_maximizer_flat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:27:49.569417+00:00
-- url     : https://prove2.me/theorems/738c053e-68ee-556d-983d-7ce754b88a5c
-- title:
--   Lemma 1 of KLL: at a maximiser, midpoint convexity forces $g(x\pm p)=g(x)$
-- statement:
--   Let $g:\mathbb Z^m\to\mathbb R$ be integer midpoint convex and let $x,p\in\mathbb Z^m$ satisfy
--
--   $$g(x-p)\le g(x)\qquad\text{and}\qquad g(x+p)\le g(x).$$
--
--   Then
--
--   $$g(x-p)=g(x)=g(x+p).$$
--
--   In the proof of Lemma 1 of Koutecký–Lassota–Ligthart, $x=x^*$ maximises $g$ over $kP\cap\mathbb Z^m$ and $x\pm p\in kP$. The equality shows that $x^*\pm p$ are maximisers too, contradicting that $x^*$ is a vertex of the convex hull $X^*$ of all maximisers.
--
--   **Formalization Note** Integer midpoint convexity is `FourBlockIP.FPT.IntMidpointConvex`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 6, proof of Lemma 1: 'Optimality of x* shows that g(x − p), g(x + p) ≤ g(x*). On the other hand, integer midpoint convexity shows that g(x*) ≤ ½ g(x − p) + ½ g(x + p) ≤ ½ g(x*) + ½ g(x*), showing that g(x*) = g(x − p) = g(x + p), i.e., x − p, x + p ∈ X*.'

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity

open FourBlockIP.FPT

namespace FourBlockIP.FPT

theorem lemma_1_maximizer_flat {m : ℕ} (g : (Fin m → ℤ) → ℝ) (hg : IntMidpointConvex g)
    (x p : Fin m → ℤ) (h1 : g (x - p) ≤ g x) (h2 : g (x + p) ≤ g x) :
    g (x - p) = g x ∧ g (x + p) = g x := by sorry

end FourBlockIP.FPT
