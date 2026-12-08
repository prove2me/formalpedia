-- Prove2me | Theorems.hex_8b.hex_ee.Thm_WernerTwoCopy_lemma_6_2
-- name    : WernerTwoCopy.lemma_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:48.564509+00:00
-- url     : https://prove2.me/theorems/8bee82fd-3e8b-5233-bbeb-5c7a106e0cd6
-- title:
--   Lemma 6.2 — compact SVD $C=\sum_{i=1}^{\mathrm{rank}\,C}\mu_iu_iv_i^*$ with $\mu_i>0$
-- statement:
--   Let $C\in M_N(\mathbb C)$ have rank $s$. Then there exist positive numbers $\mu_1,\dots,\mu_s>0$ and orthonormal families $u_1,\dots,u_s$ and $v_1,\dots,v_s$ in $\mathbb C^N$ such that
--
--   $$
--   C=\sum_{i=1}^s\mu_i\,u_iv_i^* .
--   $$
--
--   For $s=0$ the families are empty and the sum is $0$. The number of terms is exactly the rank, which is what lets Lemma 7.1 pad the decomposition to length $r$.
--
--   Differences from the source:
--   - encoding: orthonormal families $u_1,\dots,u_s$, $v_1,\dots,v_s$ → families with $u_i^*u_j=\delta_{ij}$ and $v_i^*v_j=\delta_{ij}$; reason: this is the definition of orthonormality
--   - encoding: $N$ a positive integer (Section 5.1) → $N\in\mathbb N$, $N=0$ included; reason: every vector and matrix space is zero, so the statement holds trivially there; the positive dimensions of Section 5.1 are a special case
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Lemma 6.2, Eq. (29), p. 6

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Lemma 6.2** (singular-value decomposition), arXiv:2607.24309v1, p. 6. If `C ∈ M_N(ℂ)` has rank
`s`, there are `μ_1, …, μ_s > 0` and orthonormal families `u_1, …, u_s` and `v_1, …, v_s` in `ℂ^N`
with `C = Σ_{i=1}^s μ_i u_i v_i*` (for `s = 0`: empty families and the empty sum). -/
theorem lemma_6_2 (N : ℕ) (C : Matrix (Fin N) (Fin N) ℂ) :
    ∃ (μ : Fin C.rank → ℝ) (u v : Fin C.rank → Fin N → ℂ),
      (∀ i, 0 < μ i) ∧
      (∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) ∧
      C = ∑ i, ((μ i : ℂ)) • outer (u i) (v i) := by sorry

end WernerTwoCopy
