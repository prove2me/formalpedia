-- Prove2me | Theorems.hex_80.hex_af.Thm_FullHolant_Supplement_lemma_F_6_20_segre_ruling
-- name    : FullHolant.Supplement.lemma_F_6_20_segre_ruling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:14:17.866462+00:00
-- url     : https://prove2.me/theorems/80afb2d9-9fac-555e-b65f-a1145b3566f6
-- title:
--   Lemma F.6.20 (step) — a line through $u\otimes v$ and $u'\otimes v'$ with both factors nonproportional has rank two away from its endpoints
-- statement:
--   Let $u, u', v, v' \in \mathbb C^2$ and, for $c \in \mathbb C$, consider the $2 \times 2$ flattening
--   $$M_c = u\,v^{\mathsf T} + c\, u'\,v'^{\mathsf T}$$
--   of the tensor $u \otimes v + c\,u' \otimes v'$ on the line through $u \otimes v$ and $u' \otimes v'$. Then:
--
--   1. **Determinant formula.**
--   $$\det M_c = c\,\det[u\ u']\,\det[v\ v'],$$
--   where $\det[u\ u'] = u_0u'_1 - u_1u'_0$, and similarly for $v, v'$.
--   2. **Rank two.** If $u, u'$ are nonproportional and $v, v'$ are nonproportional, then $\det M_c \neq 0$, i.e. $M_c$ has rank two, for every $c \neq 0$.
--   3. **Rank-one points.** Every pure tensor $w \otimes x$ has a singular flattening, $\det(w\,x^{\mathsf T}) = 0$.
--
--   In the proof of Lemma F.6.20, a line all of whose points are rank-one tensors therefore cannot change two tensor factors at once. Its points share all factors but one, so it lies in a single one-factor Segre ruling.
--
--   **Formalization Note.** Vectors are `Fin 2 → ℂ`, and the flattening is the matrix with entries $u_i v_j + c\,u'_i v'_j$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('A line of rank-one tensors varies in at most one factor: if two factors of two of its points were nonproportional, flattening across one of them would give rank two at a generic third point. This is a single one-factor Segre ruling'), p.F-44 (PDF p.62).

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic

namespace FullHolant.Supplement

theorem lemma_F_6_20_segre_ruling (u u' v v' : Fin 2 → ℂ) :
    (∀ c : ℂ, (Matrix.of fun i j => u i * v j + c * (u' i * v' j)).det
        = c * (u 0 * u' 1 - u 1 * u' 0) * (v 0 * v' 1 - v 1 * v' 0)) ∧
    ((u 0 * u' 1 - u 1 * u' 0) ≠ 0 → (v 0 * v' 1 - v 1 * v' 0) ≠ 0 →
      ∀ c : ℂ, c ≠ 0 → (Matrix.of fun i j => u i * v j + c * (u' i * v' j)).det ≠ 0) ∧
    (∀ w x : Fin 2 → ℂ, (Matrix.of fun i j => w i * x j).det = 0) := by sorry

end FullHolant.Supplement
