-- Prove2me | Theorems.hex_d6.hex_9d.Thm_WeilConjectures_CurveTrace_Nonreduced_reduced_geometric_generic_length
-- name    : WeilConjectures.CurveTrace.Nonreduced.reduced_geometric_generic_length
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:39:11.197002+00:00
-- url     : https://prove2.me/theorems/d69d0985-b88e-5903-a3ae-031d769ee0d4
-- title:
--   At the geometric generic point, fibre lengths of a non-reduced curve are $d$ times those of its reduction
-- statement:
--   Let $k$ be algebraically closed, $Y$ irreducible and smooth of relative dimension $1$ over $k$ with open immersion $j_Y:Y\to P$, $u:X\to Y$ flat, quasi-finite, of finite presentation, $X$ irreducible of generic multiplicity $d$, $(j,p)$ an open-in-finite model of $j_Yu$, $\Omega$ algebraically closed, $\bar\eta:\operatorname{Spec}\Omega\to Y$ over the generic point and $t$ a point of the geometric fibre of $pj$ over $j_Y\bar\eta$. Then the length of the local ring of $X\times_P\operatorname{Spec}\Omega$ at $t$ is $d$ times the length of the local ring of $X_{\mathrm{red}}\times_P\operatorname{Spec}\Omega$ at the corresponding point.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.5 and its proof, pp. 307–309; Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.17.5 (tag 01JT), p. 32; Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.21.5 (tag 00EH), p. 43. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_33.hex_c1.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeffHeavy
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.Etale
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace (genericMultiplicity)

theorem WeilConjectures.CurveTrace.Nonreduced.reduced_geometric_generic_length {k : Type} [Field k] [IsAlgClosed k]
    {X Y Q P : Scheme.{0}} (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p] (h : j ≫ p = u ≫ jY)
    [IrreducibleSpace X] (d : ℕ) (hd : ∀ i, genericMultiplicity X i = d)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (η : Spec (.of Ω) ⟶ Y) (hη : η default = genericPoint Y)
    (t : FibPt (j ≫ p) (η ≫ jY)) :
    let Z := pullback (j ≫ p) (η ≫ jY)
    let a := (geometricLift (j ≫ p) (η ≫ jY) t ≫ (pullbackSymmetry (η ≫ jY) (j ≫ p)).hom) default
    let Z' := pullback (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY)
    let a' := (geometricLift (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY)
      (reducedFibPtEquiv j p (η ≫ jY) t) ≫
        (pullbackSymmetry (η ≫ jY) (reducedOpenMap j ≫ reductionInclusion Q ≫ p)).hom) default
    (Module.length (Z.presheaf.stalk a) (Z.presheaf.stalk a)).toNat =
      d * (Module.length (Z'.presheaf.stalk a') (Z'.presheaf.stalk a')).toNat := by sorry
