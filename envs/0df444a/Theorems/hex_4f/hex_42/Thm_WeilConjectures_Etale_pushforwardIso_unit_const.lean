-- Prove2me | Theorems.hex_4f.hex_42.Thm_WeilConjectures_Etale_pushforwardIso_unit_const
-- name    : WeilConjectures.Etale.pushforwardIso_unit_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:20.388816+00:00
-- url     : https://prove2.me/theorems/4f42c3c8-907b-5eeb-b25c-1e725cee28d3
-- title:
--   A composite of canonical identifications along an isomorphism of schemes is the identity on constant sheaves
-- statement:
--   Let $e:S\cong X$ be an isomorphism of schemes and $M$ an abelian group. On the constant sheaf $M_S$, the unit $M_S\to e^{-1}_*e^{-1*}M_S$, followed by $e^{-1}_*$ of the identifications $e^{-1*}M_S\cong M_X\cong e_!M_S\cong e_*M_S$ (`constIso`, `shriekIsoOfIso`, `clopenIso`), by $e^{-1}_*e_*\cong(e^{-1}e)_*=1_*$ and by $1_*\cong\mathrm{id}$, is the identity.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Mathlib
import Definitions.hex_87.hex_6d.Def_WeilConjectures_TraceFormula_AdditivityRestLoc

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (shriekIsoOfIso)

theorem WeilConjectures.Etale.pushforwardIso_unit_const {S X : Scheme.{0}} (e : S ≅ X) (M : Ab.{1}) :
    (smallEtalePullbackPushforwardAdjunction e.inv).unit.app (const S M) ≫
      (smallEtalePushforward e.inv).map ((constIso e.inv M).hom ≫
        ((shriekIsoOfIso e).app (const S M) ≪≫ constIso e.inv M).inv ≫
        (ShriekFin.clopenIso e.hom).hom.app (const S M)) ≫
      (smallEtalePushforwardComp e.hom e.inv).hom.app (const S M) ≫
      eqToHom (congrArg (fun f => (smallEtalePushforward f).obj (const S M)) e.hom_inv_id) ≫
      (smallEtalePushforwardId S).hom.app (const S M) = 𝟙 (const S M) := by sorry
