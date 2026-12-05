-- Prove2me | Theorems.hex_c4.hex_ba.Thm_WeilConjectures_Etale_chartConfig_baseChange
-- name    : WeilConjectures.Etale.chartConfig_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:25.220428+00:00
-- url     : https://prove2.me/theorems/c4baba79-5fd7-5bbd-baf3-2aba27f41d0a
-- title:
--   Base change of a chart along a ring map
-- statement:
--   Let $K$ be a field, $\varphi:A\to B$ a map of finitely generated $K$-algebras over $K$, and a chart over $A$ ($i:X\to M$, $t:M\to P$ open immersions with $X$ noetherian, $r:M\to\mathbb A^1_A$, $p_\Gamma:P\to\mathbb P^1_A$ finite, $i\circ r$ flat, locally of finite presentation and locally quasi-finite, $p_\Gamma\circ t\circ i$ flat and locally of finite presentation, $p_\Gamma$ locally projective over $K$, $t$ the base change of $\mathbb A^1_A\subset\mathbb P^1_A$ along $p_\Gamma$). Then there is a chart over $B$ with the same properties, obtained by base change: all the squares relating $X'$, $M'$, $P'$, $\mathbb A^1_B$, $\mathbb P^1_B$, $\operatorname{Spec}B$ to their counterparts over $A$ are cartesian.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 45.6 (tag 01WL): base change of finite morphisms, p. 107. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.chartConfig_baseChange {K : Type} [Field K] {A B : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (φ : A →+* B)
    (hφ : φ.comp (algebraMap K A) = algebraMap K B)
    {X M P : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hpP : LocallyProjective K pΓ) (hA : IsPullback t r pΓ (P1.ιU A)) :
    ∃ (X' M' P' : Scheme.{0}) (i' : X' ⟶ M') (t' : M' ⟶ P') (r' : M' ⟶ 𝔸¹[B]) (pΓ' : P' ⟶ P1 B)
      (vX : X' ⟶ X) (vM : M' ⟶ M) (vP : P' ⟶ P) (g' : P1 B ⟶ P1 A),
      IsOpenImmersion i' ∧ IsOpenImmersion t' ∧ IsFinite r' ∧ IsFinite pΓ' ∧
      Flat (i' ≫ r') ∧ LocallyOfFinitePresentation (i' ≫ r') ∧ LocallyQuasiFinite (i' ≫ r') ∧
      Flat ((i' ≫ t') ≫ pΓ') ∧ LocallyOfFinitePresentation ((i' ≫ t') ≫ pΓ') ∧
      TopologicalSpace.NoetherianSpace X' ∧ LocallyProjective K pΓ' ∧
      IsPullback t' r' pΓ' (P1.ιU B) ∧
      IsPullback vX i' i vM ∧
      IsPullback vM r' r (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) (P1.ιU B) (P1.ιU A) g' ∧
      IsPullback g' (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)) ∧
      IsPullback vX (i' ≫ t') (i ≫ t) vP ∧
      IsPullback vP (pΓ' ≫ P1.π B) (pΓ ≫ P1.π A) (Spec.map (CommRingCat.ofHom φ)) ∧
      IsPullback vP pΓ' pΓ g' := by sorry
