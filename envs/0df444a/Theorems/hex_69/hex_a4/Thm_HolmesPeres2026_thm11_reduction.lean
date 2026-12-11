-- Prove2me | Theorems.hex_69.hex_a4.Thm_HolmesPeres2026_thm11_reduction
-- name    : HolmesPeres2026.thm11_reduction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:33:26.59597+00:00
-- url     : https://prove2.me/theorems/69a423ec-75ff-5936-8960-b1b948ed1b74
-- title:
--   Theorem 1.1 follows from Proposition 2.1(i), Lemma 3.1 and $f_x(\mathbf 1)>0$
-- statement:
--   For any $P$ on a finite nonempty $V$ and any $L$: if $q\,E_x[\tau_L(q)]=E[f_x(K(q))]$ for all $x$ and $q\in(0,1]$ (with $K_v-1\sim\mathrm{Bin}(L_v-1,q)$), $\sum_v(k_v-1)\Delta_vf_x(k)\le f_x(k)$ for all $x$ and $k\ge1$, and $f_x(\mathbf 1)>0$ for all $x$, then each $q\mapsto E_x[\tau_L(q)]$ and $q\mapsto\max_xE_x[\tau_L(q)]$ is strictly decreasing on $(0,1]$.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Section 4, proof of Theorem 1.1

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem thm11_reduction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (P : V → V → ℝ) (L : V → ℕ)
    (hprop : ∀ x, ∀ q ∈ Set.Ioc (0 : ℝ) 1,
      q * expCover (lazy P q) x L = binomMix (fun k => expCover P x k) (fun v => L v - 1) q)
    (hlem : ∀ x (k : V → ℕ), (∀ v, 1 ≤ k v) →
      ∑ v, ((k v : ℝ) - 1) * deltaV (expCover P x) k v ≤ expCover P x k)
    (hpos : ∀ x, 0 < expCover P x (fun _ => 1)) :
    (∀ x, StrictAntiOn (fun q => expCover (lazy P q) x L) (Set.Ioc 0 1)) ∧
      StrictAntiOn (fun q => ⨆ x, expCover (lazy P q) x L) (Set.Ioc 0 1) := by sorry

end HolmesPeres2026
