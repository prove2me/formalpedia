-- Prove2me | Theorems.hex_a5.hex_f9.Thm_WeilConjectures_Etale_supportTransport_comp_eq_id
-- name    : WeilConjectures.Etale.supportTransport_comp_eq_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:32.966528+00:00
-- url     : https://prove2.me/theorems/a5f9bfac-57a3-5074-b135-502d355c0a14
-- title:
--   Support coherence for the square $(1_U,i,it,t)$
-- statement:
--   For open immersions $i$, $t$ and the cartesian square $(1_U,i,it,t)$, on $i_!B_U$ the unit of $t_!\dashv t^*$, $t^*$ of $(it)_!\cong t_!i_!$ inverted, the restriction identification, the base change of $(it)_!$ and $i_!$ of $1^*B\cong B$ compose to the identity.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

theorem WeilConjectures.Etale.supportTransport_comp_eq_id {U M P : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (hJ : IsPullback (𝟙 U) i (i ≫ t) t) (B : Ab.{1}) :
    (shriekAdj t).unit.app ((shriek i).obj (const U B)) ≫
        (restr t).map ((shriekCompIso i t).inv.app (const U B)) ≫
        (restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj (const U B)) ≫
        (shriekCartesianIso (i ≫ t) t (𝟙 U) i hJ).hom.app (const U B) ≫
        (shriek i).map (constIso (𝟙 U) B).hom = 𝟙 _ := by sorry
