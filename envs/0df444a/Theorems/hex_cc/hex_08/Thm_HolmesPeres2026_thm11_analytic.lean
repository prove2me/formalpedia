-- Prove2me | Theorems.hex_cc.hex_08.Thm_HolmesPeres2026_thm11_analytic
-- name    : HolmesPeres2026.thm11_analytic
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:33:39.87466+00:00
-- url     : https://prove2.me/theorems/cc08e49c-3004-52d4-8974-2387673a5ccf
-- title:
--   Equation (4.4): $E[f(K(q))]/q$ is strictly decreasing when $\sum_v(k_v-1)\Delta_vf\le f$
-- statement:
--   For any $f:\mathbb N^V\to\mathbb R$ and $m\in\mathbb N^V$: if $\sum_v(k_v-1)\Delta_vf(k)\le f(k)$ for all $k\ge1$ and $f(\mathbf 1)>0$, then $q\mapsto E[f(K(q))]/q$ with $K_v(q)-1\sim\mathrm{Bin}(m_v,q)$ is strictly decreasing on $(0,1]$.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Section 4, proof of Theorem 1.1, (4.4) and the display after it

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem thm11_analytic {V : Type*} [Fintype V] [DecidableEq V] (f : (V → ℕ) → ℝ) (m : V → ℕ)
    (hg : ∀ k : V → ℕ, (∀ v, 1 ≤ k v) → ∑ v, ((k v : ℝ) - 1) * deltaV f k v ≤ f k)
    (h1 : 0 < f (fun _ => 1)) :
    StrictAntiOn (fun q => binomMix f m q / q) (Set.Ioc 0 1) := by sorry

end HolmesPeres2026
