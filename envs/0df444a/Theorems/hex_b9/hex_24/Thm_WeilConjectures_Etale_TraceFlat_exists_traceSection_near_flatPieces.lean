-- Prove2me | Theorems.hex_b9.hex_24.Thm_WeilConjectures_Etale_TraceFlat_exists_traceSection_near_flatPieces
-- name    : WeilConjectures.Etale.TraceFlat.exists_traceSection_near_flatPieces
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:21.205527+00:00
-- url     : https://prove2.me/theorems/b924d252-1448-561a-9b8b-9a05d6fb591f
-- title:
--   Trace sections exist near a point given flat pieces
-- statement:
--   Let $f:X\to Y$ be a finite morphism of schemes (universe $0$), $F$ an abelian sheaf on $Y_{ét}$, $U$ an étale $Y$-object and $u\in U$. With pieces $P_j$ of $U\times_YX$ and sections $a$, $b_j$ as in the light bundle, if each $b_j$ is $0$ or $P_j\to U$ is flat of finite presentation, there are an étale $W\to U$ whose image contains $u$ and a section $c$ of $F$ over $W$ forming a trace section with $a|_W$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for $f^{*}F$, $f_*f^{*}F$, $V\times_YX$ and its projection to $V$; they are expanded in this text.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_05.hex_4e.Def_WeilConjectures_Etale_TraceFlatGluing

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
local notation "Q" => smallEtaleBaseChange f
variable [IsFinite f]
  (F : SmallEtaleAbelianSheaf Y)
local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.exists_traceSection_near_flatPieces {I : Type*} [Finite I]
    (U : Y.Etale) (u : U.left) {P : I → X.Etale} (i : ∀ j, P j ⟶ (Q).obj U)
    (hi : ∀ j, IsOpenImmersion (i j).left)
    (hc : ⋃ j, Set.range (i j).left = Set.univ)
    (hd : ∀ j k, j ≠ k → Disjoint (Set.range (i j).left) (Set.range (i k).left))
    (a : ToType ((H).obj.obj (op U))) (b : I → ToType (F.obj.obj (op U)))
    (hpieces : ∀ j, b j = 0 ∨ (Flat ((i j).left ≫ pullback.fst U.hom f) ∧
      LocallyOfFinitePresentation ((i j).left ≫ pullback.fst U.hom f)))
    (ha : ∀ j, (G).obj.map (i j).op a = (G).obj.map (i j).op
      (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op U) (b j))) :
    ∃ (W : Y.Etale) (k : W ⟶ U) (c : ToType (F.obj.obj (op W))),
      u ∈ Set.range k.left ∧ IsTraceSection f F ((H).obj.map k.op a) c := by sorry
