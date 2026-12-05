-- Prove2me | Theorems.hex_58.hex_5c.Thm_WeilConjectures_PoincareDuality_isConstructibleTorsion_shriekGen
-- name    : WeilConjectures.PoincareDuality.isConstructibleTorsion_shriekGen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T13:09:51.468845+00:00
-- url     : https://prove2.me/theorems/585cb258-d6ca-5f10-8ac6-900684d7175d
-- title:
--   Generator sheaves are constructible
-- statement:
--   Here, for étale $j:V\to U$, `shriekGen ℓ j ν` $=j_!\Lambda_\nu$ is the generator sheaf with $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, and `shriekGenMap` the map $j'_!\Lambda_\nu\to j_!\Lambda_\nu$ induced by $h:V'\to V$. For $j$ étale, separated and quasi-compact over a locally noetherian $U$, $j_!\Lambda_\nu$ is a constructible torsion sheaf.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.isConstructibleTorsion_shriekGen {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [IsSeparated j] [QuasiCompact j] [IsLocallyNoetherian U] (ν : ℕ) :
    IsConstructibleTorsion (shriekGen ℓ j ν) := by sorry
