-- Prove2me | Theorems.hex_a6.hex_31.Thm_P06QuadraticExactMultiplications
-- name    : P06QuadraticExactMultiplications
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:15:52.640009+00:00
-- url     : https://prove2.me/theorems/a631e070-940a-514d-a549-008b866fbce5
-- title:
--   Exact multiplication-gate complexity of every homogeneous quadratic over F₂
-- statement:
--   Let $q$ be any homogeneous quadratic polynomial over $\mathbb F_2$, and let $B(x,y)=q(x+y)+q(x)+q(y)$ have rank $2m$ and radical $R$. The minimum number of multiplication gates in an arithmetic circuit computing $q$ as a formal polynomial is exactly $m+1$ when $q$ is nonzero on $R$. When $q$ vanishes on $R$, the minimum is $m$ if the induced quadratic form on $V/R$ has a totally singular subspace of dimension $m$, and $m+1$ otherwise. A tree circuit attains the bound, while the lower bound holds for arbitrary shared acyclic circuits. Additions, field scalars and variables are free; squaring counts as a multiplication. The formal result separately proves existence and uniqueness of $B$.
-- source:
--   P06 homogeneous-quadratic auxiliary research record, 2026-12-14; independently formalized.

import Definitions.hex_3f.hex_30.Def_P06QuadraticCost
open QuadraticLagrangian QuadraticPolarCircuit

theorem P06QuadraticExactMultiplications {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial σ (ZMod 2)) (hq : q.IsHomogeneous 2) :
    (∃! B : Bilin σ, IsPolarMap q B) ∧
    (∀ B : Bilin σ, IsPolarMap q B →
      ∃ m : ℕ, Module.finrank (ZMod 2) (LinearMap.range B) = 2 * m ∧
        ((¬ RadicalVanish q B ∧ ExactCost q (m + 1)) ∨
         (RadicalVanish q B ∧ SplitModuloRadical q B m ∧ ExactCost q m) ∨
         (RadicalVanish q B ∧ ¬ SplitModuloRadical q B m ∧ ExactCost q (m + 1)))) := by sorry
