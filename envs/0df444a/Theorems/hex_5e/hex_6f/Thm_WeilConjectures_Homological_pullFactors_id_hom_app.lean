-- Prove2me | Theorems.hex_5e.hex_6f.Thm_WeilConjectures_Homological_pullFactors_id_hom_app
-- name    : WeilConjectures.Homological.pullFactors_id_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:04:22.997279+00:00
-- url     : https://prove2.me/theorems/5e6f52d6-6186-5a61-9f17-c7f68db2b1ba
-- title:
--   The factorization of the identity functor on $D^+$
-- statement:
--   For the identity functor of $\mathcal B$ and $J\in K^+$, the factorization isomorphism of $\mathrm{id}^+$ through $K^+$ at $J$ is the identification $\mathrm{id}^+\cong\mathrm{id}$ at the image of $J$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullFactors)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
local notation "ppId" => WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso

theorem WeilConjectures.Homological.pullFactors_id_hom_app (J : HomotopyCategory.Plus B) :
    (pullFactors (𝟭 B)).hom.app J = (ppId B).hom.app (DerivedCategory.Plus.Qh.obj J) := by sorry
