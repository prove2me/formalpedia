-- Prove2me | Theorems.hex_c0.hex_3e.Thm_WeilConjectures_Etale_RSts_shriekCartesianIso_targetFiberIso_coeff
-- name    : WeilConjectures.Etale.RSts.shriekCartesianIso_targetFiberIso_coeff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:07:22.850538+00:00
-- url     : https://prove2.me/theorems/c03efbf8-2b4a-5cb7-a19a-6eb578cc8ace
-- title:
--   Compatibility of coefficients along two cartesian squares
-- statement:
--   For open immersions $a:X\to P$, $a':X'\to P'$ in a cartesian square over $v_P:P'\to P$, a map $i_F:P_s\to P'$ and $k=i_F\circ v_P$, the pullback along $i_F$ of the cartesian identification for $a$, followed by the cartesian identification for $a'$ and the inverse of the target fibre isomorphism, equals the composition isomorphism $i_F^*v_P^*\cong k^*$ at the target coefficient.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace commutes with étale base change on stalks”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit

open WeilConjectures WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.HigherDirectImage
set_option autoImplicit false
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.CompactTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.RSts.shriekCartesianIso_targetFiberIso_coeff {X P X' P' Ps : Scheme.{0}} (a : X ⟶ P) [IsOpenImmersion a] (a' : X' ⟶ P') [IsOpenImmersion a']
    {vX : X' ⟶ X} {vP : P' ⟶ P} (hJf : IsPullback vX a' a vP) (iF : Ps ⟶ P') {k : Ps ⟶ P} (hk : iF ≫ vP = k)
    {uF : pullback a k ⟶ X'} (hJ' : IsPullback uF (pullback.snd a k) a' iF) (Λ : Ab.{1}) :
    (smallEtalePullback iF).map ((shriekCartesianIso a vP vX a' hJf).hom.app (const X Λ) ≫
        (shriek a').map (constIso vX Λ).hom) ≫
      ((shriekCartesianIso a' iF uF (pullback.snd a k) hJ').hom.app (const X' Λ) ≫
        (shriek (pullback.snd a k)).map (constIso uF Λ).hom) ≫ (targetFiberIso a k Λ).inv =
    (smallEtalePullbackComp iF vP).inv.app (targetCoefficient a Λ) ≫
      eqToHom (congrArg (fun m : Ps ⟶ P => (smallEtalePullback m).obj (targetCoefficient a Λ)) hk) := by sorry
