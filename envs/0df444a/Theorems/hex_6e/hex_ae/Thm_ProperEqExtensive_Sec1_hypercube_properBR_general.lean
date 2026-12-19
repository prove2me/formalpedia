-- Prove2me | Theorems.hex_6e.hex_ae.Thm_ProperEqExtensive_Sec1_hypercube_properBR_general
-- name    : ProperEqExtensive.Sec1.hypercube_properBR_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:51:35.035262+00:00
-- url     : https://prove2.me/theorems/6eaeafb5-8955-5ef6-bc1e-cd2a143739c7
-- title:
--   Hypercube proper best response for arbitrary $u$ (flip and sort $|u|$)
-- statement:
--   This is the hypercube proper best response of Section 1.1 for an arbitrary utility vector, removing the "without loss of generality" normalization made before equation (1).
--
--   Let $u\in\mathbb R^d$ be any utility vector on the hypercube $\{0,1\}^d$. Let $\tau$ be a permutation of the coordinates that sorts $|u|$ increasingly:
--
--   $$|u_{\tau(1)}|\le|u_{\tau(2)}|\le\dots\le|u_{\tau(d)}| .$$
--
--   Let $0<\epsilon\le1$ and $0<\hat\epsilon\le\epsilon^{2^d+1}/(16\cdot4^d(2d+1))$. Define $x\in[0,1]^d$ by
--
--   $$x_k=\begin{cases}1-\hat\epsilon^{\,\tau^{-1}(k)} & \text{if } u_k>0,\\ \hat\epsilon^{\,\tau^{-1}(k)} & \text{if } u_k\le 0.\end{cases}$$
--
--   Then $x$ is an $\epsilon$-proper best response to $u$ in the sense of Definition 3.1.
--
--   So the algorithm of Section 1.1 needs only to flip the coordinates with positive utility and sort the $d$ numbers $|u_k|$. The coordinate with the least at stake receives the largest perturbation $\hat\epsilon$, and the one with the most at stake the smallest, $\hat\epsilon^{\,d}$. This makes precise the source's "By symmetry, we may assume without loss of generality that the entries of $u$ are sorted and all nonpositive".
--
--   **Formalization Note** Coordinates and ranks are indexed from $0$, so the exponent is $\tau^{-1}(k)+1$. The vertex set is the image of `Fin d → Bool`, and Definition 3.1 is `IsEpsProperBRVert`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.1 'Special case: the hypercube', the symmetry reduction before equation (1) and equation (1), pp. 2-3 (PDF pp. 4-5).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec1

open ProperEqExtensive

theorem hypercube_properBR_general {d : ℕ} (u : Fin d → ℝ) (τ : Equiv.Perm (Fin d))
    (hτ : ∀ i j : Fin d, i ≤ j → |u (τ i)| ≤ |u (τ j)|) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (e : ℝ) (he0 : 0 < e) (he : e ≤ ε ^ (2 ^ d + 1) / (16 * ((2 : ℝ) ^ d) ^ 2 * (2 * d + 1))) :
    IsEpsProperBRVert (Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0))
      u ε (fun k => if 0 < u k then 1 - e ^ ((τ.symm k).val + 1) else e ^ ((τ.symm k).val + 1)) := by
  sorry

end ProperEqExtensive.Sec1
