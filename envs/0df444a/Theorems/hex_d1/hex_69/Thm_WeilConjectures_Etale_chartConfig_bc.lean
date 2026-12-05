-- Prove2me | Theorems.hex_d1.hex_69.Thm_WeilConjectures_Etale_chartConfig_bc
-- name    : WeilConjectures.Etale.chartConfig_bc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:30.594161+00:00
-- url     : https://prove2.me/theorems/d1690cbd-2ee2-5dca-81a5-45ac4219a27d
-- title:
--   The chart of an elementary fibration after base change to a stage
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. Let $K$ be a field, $\varphi:B\to A'$ a map of finitely generated $K$-algebras over $K$, $e:W\to X$ an open immersion and $u:W\to\mathbb A^1_B$ étale with $f\circ e=\mathrm{pr}\circ u$ and $\pi\circ e=u$ followed by $\mathbb A^1_B\subset\mathbb P^1_B$, with $\pi$ and $f$ locally projective over $K$. Then over $A'$ there is a chart $(i',t',r',p_\Gamma')$ with $t'\circ i'$ the inclusion $W_{A'}\to X_{A'}$ and $\pi_{A'}\circ p_\Gamma'$ the projection $X_{A'}\to\operatorname{Spec}A'$: $i'$, $t'$ open immersions, $r'$ and $p_\Gamma'$ finite, $i'\circ r'$ flat, locally of finite presentation and locally quasi-finite with fibres of dimension $\le 0$, $p_\Gamma'\circ t'\circ i'$ flat and locally of finite presentation, $W_{A'}$ noetherian, $X_{A'}\to\operatorname{Spec}A'$ proper and locally projective, $r'$ and $p_\Gamma'$ locally projective, $t'$ the base change of $\mathbb A^1_{A'}\subset\mathbb P^1_{A'}$ along $p_\Gamma'$, and the squares relating it to $W\to X\times_{\mathbb P^1_B}\mathbb A^1_B$ and to $\mathbb A^1_{A'}\to\mathbb A^1_B$, $\mathbb P^1_{A'}\to\mathbb P^1_B$ cartesian.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 45.6 (tag 01WL): base change of finite morphisms, p. 107. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.AcycLocal (piA1)
local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.chartConfig_bc {K : Type} [Field K] {B A' : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : B →+* A')
    (hφ : φ.comp (algebraMap K B) = algebraMap K A') (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] (u : W ⟶ 𝔸¹[B]) [AlgebraicGeometry.Etale u]
    (hu : e ≫ D.f = u ≫ piA1 B) (hπ : e ≫ D.π = u ≫ P1.ιU B)
    (hpP : LocallyProjective K D.π) (hf : LocallyProjective K D.f) :
    ∃ (M' : Scheme.{0}) (i' : bcW D e φ ⟶ M') (t' : M' ⟶ bcP D φ) (r' : M' ⟶ 𝔸¹[A'])
      (pΓ' : bcP D φ ⟶ P1 A') (vM : M' ⟶ pullback D.π (P1.ιU B))
      (uA : 𝔸¹[A'] ⟶ 𝔸¹[B]) (g' : P1 A' ⟶ P1 B),
      IsOpenImmersion i' ∧ IsOpenImmersion t' ∧ IsFinite r' ∧ IsFinite pΓ' ∧
      Flat (i' ≫ r') ∧ LocallyOfFinitePresentation (i' ≫ r') ∧ LocallyQuasiFinite (i' ≫ r') ∧
      Flat ((i' ≫ t') ≫ pΓ') ∧ LocallyOfFinitePresentation ((i' ≫ t') ≫ pΓ') ∧
      TopologicalSpace.NoetherianSpace (bcW D e φ) ∧
      IsProper (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))) ∧
      LocallyProjective K pΓ' ∧ LocallyProjective K r' ∧
      LocallyProjective K (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))) ∧
      (∀ y : 𝔸¹[A'], topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ 0) ∧
      i' ≫ t' = bcE D e φ ∧
      pΓ' ≫ P1.π A' = pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)) ∧
      IsPullback t' r' pΓ' (P1.ιU A') ∧
      (i' ≫ t') ≫ pΓ' = (i' ≫ r') ≫ P1.ιU A' ∧
      bcE D e φ ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)) =
        (i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A')) ∧
      IsPullback (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ)))) i'
        (pullback.lift e u hπ) vM ∧
      IsPullback vM r' (pullback.snd D.π (P1.ιU B)) uA ∧
      IsPullback uA (P1.ιU A') (P1.ιU B) g' ∧
      IsPullback g' (P1.π A') (P1.π B) (Spec.map (CommRingCat.ofHom φ)) := by sorry
