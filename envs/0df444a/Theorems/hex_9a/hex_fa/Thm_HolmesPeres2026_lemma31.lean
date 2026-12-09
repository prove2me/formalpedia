-- Prove2me | Theorems.hex_9a.hex_fa.Thm_HolmesPeres2026_lemma31
-- name    : HolmesPeres2026.lemma31
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:33:00.032469+00:00
-- url     : https://prove2.me/theorems/9afa44aa-a40e-5ff4-bbd7-7bbca5952272
-- title:
--   Lemma 3.1: $\sum_v(k_v-1)\Delta_vf_x(k)\le f_x(k)$
-- statement:
--   Let $P$ be an irreducible transition matrix on a finite set $V$ with $|V|\ge2$. For every $x$ and every $k\in\mathbb N^V$ with $k\ge1$: $\sum_{v}(k_v-1)\Delta_vf_x(k)\le f_x(k)$, where $\Delta_vf_x(k)=f_x(k)-f_x(k-e_v)$ if $k_v\ge2$ and $0$ otherwise.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Lemma 3.1, inequality (3.1)

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem lemma31 {V : Type*} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (hP : IsStochastic P) (hirr : IsIrreducible P)
    (hV : 2 ≤ Fintype.card V)
    (x : V) (k : V → ℕ) (hk : ∀ v, 1 ≤ k v) :
    ∑ v, ((k v : ℝ) - 1) * deltaV (expCover P x) k v ≤ expCover P x k := by sorry

end HolmesPeres2026
