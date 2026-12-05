-- Prove2me | Theorems.hex_b5.hex_3d.Thm_WeilConjectures_Etale_TraceFlat_exists_split_supported_section
-- name    : WeilConjectures.Etale.TraceFlat.exists_split_supported_section
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:25.352229+00:00
-- url     : https://prove2.me/theorems/b53d0a1f-3e6d-5e72-b678-8453111ffc1b
-- title:
--   A supported section splits near a geometric point with pieces inside the open
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to Y$ finite (universe $0$); for an abelian sheaf $F$ on $Y_{ét}$ consider $j_!(p\circ j)^{*}F$ and the forget-support map $j_!(p\circ j)^{*}F\to p^{*}F$. Let $s$ be a geometric point with algebraically closed field, $V$ a neighbourhood and $a$ a section of $p_*j_!(p\circ j)^{*}F$ over $V$. There are a smaller neighbourhood $W$, open pieces $D_t$ of $W\times_YP$ indexed by the fibre points over $s$, disjoint and covering, and sections $b_t$ of $F$ over $W$ with $b_t=0$ unless $D_t$ lies over $j(U)$, such that the image of $a$ in $p_*p^{*}F$ and the unit image of $b_t$ agree on $D_t$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Y) [IsFinite p] {K : Type} [Field K] [IsAlgClosed K]
  (s : Spec (.of K) ⟶ Y) (F : SmallEtaleAbelianSheaf Y)
local notation "G" => Functor.obj (smallEtalePullback p) F
local notation "H" => Functor.obj (smallEtalePushforward p) G
local notation "Hs" => Functor.obj (smallEtalePushforward p)
  (Functor.obj (smallEtalePullback (j ≫ p) ⋙ shriek j) F)
local notation "Q" => smallEtaleBaseChange p
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.exists_split_supported_section (V : Y.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V) (a : ToType ((Hs).obj.obj (op V))) :
    let α := (smallEtalePushforward p).map ((forgetSupport j p).app F)
    ∃ (W : Y.Etale) (w : (Scheme.pointSmallEtale s).fiber.obj W) (g : W ⟶ V)
      (D : FibPt p s → P.Etale) (i : ∀ t, D t ⟶ (Q).obj W)
      (b : FibPt p s → ToType (F.obj.obj (op W))),
      (Scheme.pointSmallEtale s).fiber.map g w = x ∧
      (∀ t, IsOpenImmersion (i t).left) ∧
      (⋃ t, Set.range (i t).left = Set.univ) ∧
      (∀ t u, t ≠ u → Disjoint (Set.range (i t).left) (Set.range (i u).left)) ∧
      (∀ t, b t = 0 ∨ Set.range (D t).hom ⊆ Set.range j) ∧
      (∀ t, (G).obj.map (i t).op ((H).obj.map g.op (α.hom.app (op V) a)) =
        (G).obj.map (i t).op
          (((smallEtalePullbackPushforwardAdjunction p).unit.app F).hom.app (op W) (b t))) := by sorry
