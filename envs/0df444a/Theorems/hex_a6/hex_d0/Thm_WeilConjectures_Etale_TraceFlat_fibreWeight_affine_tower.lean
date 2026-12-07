-- Prove2me | Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_affine_tower
-- name    : WeilConjectures.Etale.TraceFlat.fibreWeight_affine_tower
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:18.804383+00:00
-- url     : https://prove2.me/theorems/a6d02287-e4fc-5906-9cbf-556e72d07663
-- title:
--   Fibre weights multiply along an affine tower
-- statement:
--   Let $K$ be algebraically closed and $K\to R\to S$ finite with $R\to S$ flat, and $a:\operatorname{Spec}K\to\operatorname{Spec}R$ a $K$-point (universe $0$). For a fibre point $w$ of $\operatorname{Spec}S\to\operatorname{Spec}R$ over $a$, the weight of $w$ as a point of $\operatorname{Spec}S$ over $K$ is the weight of $a$ over $K$ times the weight of $w$ over $a$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the three spectra maps and the point $a$; they are expanded in this text.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_2d.Def_WeilConjectures_Etale_TraceFlatCompositionAffineWeight

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open private WeilConjectures.Etale.TraceFlat.affine_tower_comp from Definitions.hex_c3.hex_2d.Def_WeilConjectures_Etale_TraceFlatCompositionAffineWeight
open private affine_tower_comp from Definitions.hex_c3.hex_2d.Def_WeilConjectures_Etale_TraceFlatCompositionAffineWeight
open private WeilConjectures.Etale.TraceFlat.rational_section from Definitions.hex_c3.hex_2d.Def_WeilConjectures_Etale_TraceFlatCompositionAffineWeight
open private rational_section from Definitions.hex_c3.hex_2d.Def_WeilConjectures_Etale_TraceFlatCompositionAffineWeight
variable {K R S : Type} [Field K] [IsAlgClosed K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
  [Algebra R K] [IsScalarTower K R K]
  [Module.Finite K R] [Module.Finite K S] [Module.Finite R S] [Module.Flat R S]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K R))
local notation "fg" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "one" => 𝟙 (Spec (CommRingCat.of K))
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.fibreWeight_affine_tower (w : FibPt f a) :
    letI : IsFinite f := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    letI : IsFinite g := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    letI : IsFinite fg := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    fibreWeight fg one ⟨w.val, by
      rw [← affine_tower_comp (K := K) (R := R) (S := S), ← Category.assoc, w.property]
      exact rational_section⟩ =
      fibreWeight g one ⟨a, rational_section (K := K) (R := R)⟩ * fibreWeight f a w := by sorry
