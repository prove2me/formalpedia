-- Prove2me | Theorems.hex_6f.hex_c3.Thm_WeilConjectures_PoincareDuality_shriekGen_torsion
-- name    : WeilConjectures.PoincareDuality.shriekGen_torsion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T13:09:51.619663+00:00
-- url     : https://prove2.me/theorems/6fc3cc19-1695-5563-8573-05892312198f
-- title:
--   Generator sheaves are killed by ℓ^{ν+1}
-- statement:
--   Here, for étale $j:V\to U$, `shriekGen ℓ j ν` $=j_!\Lambda_\nu$ is the generator sheaf with $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, and `shriekGenMap` the map $j'_!\Lambda_\nu\to j_!\Lambda_\nu$ induced by $h:V'\to V$. $\ell^{\nu+1}$ kills $j_!\Lambda_\nu$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.shriekGen_torsion {V U : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) :
    (ℓ ^ (ν + 1)) • 𝟙 (shriekGen ℓ j ν) = 0 := by sorry
