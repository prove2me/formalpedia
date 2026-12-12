-- Prove2me | Theorems.hex_94.hex_0c.Thm_WernerTwoCopy_eq_18_20
-- name    : WernerTwoCopy.eq_18_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:47.426486+00:00
-- url     : https://prove2.me/theorems/940c11b8-ff43-5fd7-926e-16a3fcba4ac8
-- title:
--   Eqs. (18)–(20) — $\mathrm{vec}$ is an isometric linear bijection; $\mathrm{tr}_2(xy^*)=XY^*$, $\mathrm{tr}_1(xy^*)=(Y^*X)^T$
-- statement:
--   The row-major vectorization $\mathrm{vec}:M_{d_1,d_2}(\mathbb C)\to\mathbb C^{d_1}\otimes\mathbb C^{d_2}$ is a linear bijection and an isometry:
--
--   $$
--   \langle\mathrm{vec}(X),\mathrm{vec}(Y)\rangle=\langle X,Y\rangle_F,\qquad \|\mathrm{vec}(X)\|=\|X\|_F .
--   $$
--
--   If $x=\mathrm{vec}(X)$ and $y=\mathrm{vec}(Y)$, then
--
--   $$
--   \mathrm{tr}_2(xy^*)=XY^*,\qquad \mathrm{tr}_1(xy^*)=(Y^*X)^T .
--   $$
--
--   These identities compute the marginals of rank-one operators and give the four-state identity (Lemma 6.6).
--
--   Differences from the source:
--   - encoding: "vec is a linear bijection" → there is a $\mathbb C$-linear equivalence whose underlying map is $\mathrm{vec}$; reason: a linear equivalence is exactly a linear bijection
--   - encoding: $\|\mathrm{vec}(X)\|=\|X\|_F$ → $\|\mathrm{vec}(X)\|^2=\|X\|_F^2$; reason: both norms are nonnegative, so the squared identity is equivalent
--   - encoding: $d_1,d_2$ positive integers (Sections 5.1, 5.5) → $d_1,d_2\in\mathbb N$, $0$ included; reason: every vector and matrix space is zero, so the statement holds trivially there; the positive dimensions of Section 5.1 are a special case
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Section 5.7, Eqs. (18)–(20), p. 5

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_0e.hex_4f.Def_WernerTwoCopy_Vec

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Eqs. (18)–(20)**, arXiv:2607.24309v1, p. 5. The row-major vectorization
`vec : M_{d1,d2}(ℂ) → ℂ^{d1} ⊗ ℂ^{d2}` is a linear bijection and an isometry,
`⟨vec X, vec Y⟩ = ⟨X, Y⟩_F` and `‖vec X‖ = ‖X‖_F` (18); and for `x = vec X`, `y = vec Y`,
`tr₂(x y*) = X Y*` (19) and `tr₁(x y*) = (Y* X)ᵀ` (20). -/
theorem eq_18_20 (d1 d2 : ℕ) :
    (∃ e : Matrix (Fin d1) (Fin d2) ℂ ≃ₗ[ℂ] (Fin d1 × Fin d2 → ℂ), ⇑e = vec) ∧
    (∀ X Y : Matrix (Fin d1) (Fin d2) ℂ, star (vec X) ⬝ᵥ vec Y = frobInner X Y) ∧
    (∀ X : Matrix (Fin d1) (Fin d2) ℂ, vecNormSq (vec X) = frobSq X) ∧
    (∀ X Y : Matrix (Fin d1) (Fin d2) ℂ, tr2 (outer (vec X) (vec Y)) = X * Yᴴ) ∧
    (∀ X Y : Matrix (Fin d1) (Fin d2) ℂ, tr1 (outer (vec X) (vec Y)) = (Yᴴ * X)ᵀ) := by sorry

end WernerTwoCopy
