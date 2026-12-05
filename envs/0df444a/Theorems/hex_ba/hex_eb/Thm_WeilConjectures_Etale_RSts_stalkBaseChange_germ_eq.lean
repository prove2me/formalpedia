-- Prove2me | Theorems.hex_ba.hex_eb.Thm_WeilConjectures_Etale_RSts_stalkBaseChange_germ_eq
-- name    : WeilConjectures.Etale.RSts.stalkBaseChange_germ_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:07:49.944235+00:00
-- url     : https://prove2.me/theorems/baeb17d8-baca-5a69-9172-5efbbbd1cceb
-- title:
--   The stalk base change of a germ at an étale neighbourhood
-- statement:
--   For an étale $W\to S$, $f:P\to S$ quasi-compact quasi-separated, $P'=P\times_SW$ with $f'$ quasi-compact, and a class $x$, the stalk base change of the germ of $x$ at $(W,s')$ equals the stalk, on the fibre over $s'$, of the restriction of the base-changed class (through the diagonal section) composed with the coefficient map $c$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace commutes with étale base change on stalks”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison

open WeilConjectures WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.HigherDirectImage
set_option autoImplicit false
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CompactTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.RSts.stalkBaseChange_germ_eq {S P P' : Scheme.{0}} (W : S.Etale) {f : P ⟶ S} {f' : P' ⟶ W.left} {vP : P' ⟶ P}
    (hPf : IsPullback vP f' f W.hom) [QuasiCompact f] [QuasiSeparated f] (hqc : QuasiCompact f')
    (hqs : QuasiSeparated f')
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ W.left) (G : SmallEtaleAbelianSheaf P)
    (x : Abelian.Ext (freeSheaf (smallEtaleSiteTopology P) ((smallEtaleBaseChange f).obj W)) G 2)
    {iF : pullback f (s' ≫ W.hom) ⟶ P'} (hfst : iF ≫ vP = pullback.fst f (s' ≫ W.hom))
    (hsnd : iF ≫ f' = pullback.snd f (s' ≫ W.hom) ≫ s')
    (c : (smallEtalePullback iF).obj ((smallEtalePullback vP).obj G) ⟶
      (smallEtalePullback (pullback.fst f (s' ≫ W.hom))).obj G)
    (hc : c = (smallEtalePullbackComp iF vP).inv.app G ≫
      eqToHom (congrArg (fun m : pullback f (s' ≫ W.hom) ⟶ P => (smallEtalePullback m).obj G) hfst)) :
    stalkBaseChange f (s' ≫ W.hom) 2 G
      ((Scheme.pointSmallEtale (s' ≫ W.hom)).toPresheafFiber W (Over.homMk s' rfl)
        ((higherDirectImage f 2).obj G).obj ((toHigherDirectImage f 2 G).app (op W) x)) =
    cohomologyToStalk (pullback.snd f (s' ≫ W.hom)) 2 _
      (WeilConjectures.P1Proper.ElemFib.extTopEquiv _ 2
        ((GabberAffine.res iF ((smallEtalePullback vP).obj G) 2
          ((Abelian.Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology P')).map (GabberAffine.tZ f'))).comp
            ((relHPre f' 2 ((smallEtalePullback vP).obj G)).map (diagSec W : topEtale W.left ⟶ _).op
              (relHBaseChange hPf 2 G W x)) (zero_add 2))).comp (Abelian.Ext.mk₀ c) (add_zero 2))) := by sorry
