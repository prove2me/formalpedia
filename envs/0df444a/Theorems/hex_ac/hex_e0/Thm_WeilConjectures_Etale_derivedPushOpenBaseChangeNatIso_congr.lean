-- Prove2me | Theorems.hex_ac.hex_e0.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_congr
-- name    : WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_congr
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:33:57.828619+00:00
-- url     : https://prove2.me/theorems/ace0777c-d22a-5d89-a439-796d225d418d
-- title:
--   The derived open base change isomorphism and transport along an equality
-- statement:
--   For a cartesian square $(j_P,s,g,j_V)$ with open immersions $j_P$, $j_V$ and $s=s'$, the derived open base change isomorphism followed by the transport along $s=s'$ is the isomorphism for the square with $s'$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_congr {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    {s s' : P ⟶ V} (hs : s = s') (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV]
    (H : IsPullback jP s g jV) (H' : IsPullback jP s' g jV)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedPushOpenBaseChangeNatIso jP s g jV H).hom.app M ≫
        (eqToHom (congrArg (fun m ↦ derivedPush m) hs)).app ((pullPlus (restr jP)).obj M) =
      (derivedPushOpenBaseChangeNatIso jP s' g jV H').hom.app M := by sorry
