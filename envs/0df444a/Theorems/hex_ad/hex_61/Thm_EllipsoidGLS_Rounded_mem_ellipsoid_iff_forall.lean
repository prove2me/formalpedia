-- Prove2me | Theorems.hex_ad.hex_61.Thm_EllipsoidGLS_Rounded_mem_ellipsoid_iff_forall
-- name    : EllipsoidGLS.Rounded.mem_ellipsoid_iff_forall
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:02:25.31814+00:00
-- url     : https://prove2.me/theorems/ad61ce68-1512-539b-a541-0830d1fbc3d9
-- title:
--   Support-function description of an ellipsoid
-- statement:
--   Let $A$ be a symmetric positive definite $n\times n$ real matrix and $z\in\mathbb R^n$, and let
--
--   $$E(z,A)=\{x\in\mathbb R^n : (x-z)^{\mathsf T}A^{-1}(x-z)\le 1\}$$
--
--   be the ellipsoid with centre $z$ and shape matrix $A$, as in (10) of the paper. Then a point $x$ lies in $E(z,A)$ if and only if
--
--   $$\bigl(v^{\mathsf T}(x-z)\bigr)^2\le v^{\mathsf T}Av\qquad\text{for every } v\in\mathbb R^n .$$
--
--   Equivalently, the support function of $E(z,A)-z$ is $v\mapsto\sqrt{v^{\mathsf T}Av}$. This description involves no matrix inverse, so it makes inclusions between ellipsoids follow from comparisons of quadratic forms: if $v^{\mathsf T}Av\le v^{\mathsf T}Bv$ for all $v$, then $E(z,A)\subseteq E(z,B)$.
--
--   **Formalization Note** $\mathbb R^n$ is `Fin n → ℝ`, the ellipsoid is the platform's `LinearOptimization.ellipsoid z A`, and positive definiteness is Mathlib's `Matrix.PosDef`.
-- source:
--   Grötschel–Lovász–Schrijver, The ellipsoid method and its consequences in combinatorial optimization, Combinatorica 1 (1981) 169–197, https://doi.org/10.1007/bf02579273, §2 (10), p. 174; the ellipsoid E(z,A) of (10). Standard fact used implicitly in the proofs of Lemmas (2.2)–(2.3).

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run

namespace EllipsoidGLS.Rounded

open Matrix

theorem mem_ellipsoid_iff_forall {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (z x : Fin n → ℝ) :
    x ∈ LinearOptimization.ellipsoid z A ↔
      ∀ v : Fin n → ℝ, (v ⬝ᵥ (x - z)) ^ 2 ≤ v ⬝ᵥ A.mulVec v := by sorry

end EllipsoidGLS.Rounded
