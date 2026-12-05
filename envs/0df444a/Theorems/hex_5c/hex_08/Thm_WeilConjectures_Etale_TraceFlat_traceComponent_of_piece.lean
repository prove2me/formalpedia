-- Prove2me | Theorems.hex_5c.hex_08.Thm_WeilConjectures_Etale_TraceFlat_traceComponent_of_piece
-- name    : WeilConjectures.Etale.TraceFlat.traceComponent_of_piece
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:42:10.020146+00:00
-- url     : https://prove2.me/theorems/5c081ab7-98b3-59a8-a6ee-28b302af6c79
-- title:
--   Stalk components of a section agreeing with a unit image on a piece
-- statement:
--   Let $f:X\to Y$ be a finite morphism of schemes (universe $0$) and $F$ an abelian sheaf on $Y_{ét}$. Let $P\to V\times_YX$ be an étale map, $a$ a section of $f_*f^{*}F$ over $V$ and $b$ a section of $F$ over $V$ such that $a$ and the unit image of $b$ agree on $P$. For a geometric point $q$ of $V$ and a fibre point $u$ of $P\to V$ over $q$, the component of the germ of $a$ at the corresponding fibre point of $f$ is the germ of $b$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for $f^{*}F$, $f_*f^{*}F$, $V\times_YX$ and its projection to $V$; they are expanded in this text.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_97.hex_2c.Def_WeilConjectures_Etale_TraceFlatPiece
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ)
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (F : SmallEtaleAbelianSheaf Y) (V : Y.Etale)
local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G
local notation "Z" => Functor.obj (smallEtaleBaseChange f) V
local notation "p" => pullback.fst V.hom f
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.traceComponent_of_piece {P : X.Etale} (i : P ⟶ (Z))
    (a : ToType ((H).obj.obj (op V))) (b : ToType (F.obj.obj (op V)))
    (ha : (G).obj.map i.op a = (G).obj.map i.op
      (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op V) b))
    {K : Type} [Field K] [IsAlgClosed K] (q : Spec (.of K) ⟶ V.left)
    (u : FibPt (i.left ≫ p) q) :
    let s := q ≫ V.hom
    let x : (Scheme.pointSmallEtale s).fiber.obj V := Over.homMk q rfl
    let t := fibPtEquiv (IsPullback.of_hasPullback V.hom f).flip q (piecePoint p q i.left u)
    traceComponent f s F t (germ H x a) = germ F x b := by sorry
