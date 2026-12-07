-- Prove2me | Theorems.hex_6b.hex_1c.Thm_WeilConjectures_TraceFormula_Glue_finishBase_rawLanMate_on_injection_abstract
-- name    : WeilConjectures.TraceFormula.Glue.finishBase_rawLanMate_on_injection_abstract
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:06:20.536317+00:00
-- url     : https://prove2.me/theorems/6b1ce203-e722-5cf8-b0c1-adbfa24ab138
-- title:
--   Under the hypotheses stated below, the mate `rawLan_relHMate` of the base change of relative Ext presheaves along a cofiltered limit is computed, on a class coming from a stage, by `relHBaseChange`
-- statement:
--   Let $X$ and $Y$ be schemes, $I$ a small cofiltered category, $E\colon I\to Y_{\mathrm{et}}$ a functor to étale $Y$-schemes (`Y.Etale`), $C$ a cone over the underlying diagram of schemes `Etale.ProLim.Ed E` which is a limit cone ($h_c$), and $p\colon C.\mathrm{pt}\to Y$ a morphism such that for every $j$ the projection of $C$ to $E(j)$ followed by the structure morphism of $E(j)$ equals $p$ ($h_p$). Suppose that the transition morphisms of $E$ are affine and that every scheme $E(i)$ is quasi-compact and quasi-separated. Let $g\colon X\to Y$, $b\colon X_b\to C.\mathrm{pt}$ and $P\colon X_b\to X$ be morphisms of schemes forming a cartesian square $H$ (`IsPullback P b g p`). Let $i$ be an object of $I$, $V$ an étale scheme over $E(i)$ that is quasi-compact and quasi-separated, $q$ a natural number, $G$ an abelian sheaf on the small étale site of $X$, $l$ an object of `Over i`, and $x$ an element of $\operatorname{Ext}^q$ from the free abelian sheaf on the base change along $g$ of the stage `Etale.ProLim.stageObj i V l` to $G$.
--
--   Then the component of `rawLan_relHMate H q G` at the limit object `Etale.ProLim.limObj i V`, evaluated on the element corresponding under `Etale.ProLim.lanObjIso hc p hp i V (Etale.relHPre g q G)` to the image of $x$ in the colimit over the stages (at index $l$), equals the image of `Etale.relHBaseChange H q G (stageObj i V l) x` under the restriction map of the presheaf `Etale.relHPre b q (P^*G)` along `Etale.ProLim.canon p hp i V l`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_0c.hex_6e.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanHigherBC
set_option autoImplicit false

set_option Elab.async false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ProLim
open WeilConjectures.TraceFormula.Glue
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Glue.finishBase_rawLanMate_on_injection_abstract
    {X Y : Scheme.{0}} {I : Type} [SmallCategory I] [IsCofiltered I]
    {E : I ⥤ Y.Etale} {C : Cone (WeilConjectures.Etale.ProLim.Ed E)} (hc : IsLimit C) (p : C.pt ⟶ Y)
    (hp : ∀ j, C.π.app j ≫ (E.obj j).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (g : X ⟶ Y) {Xb : Scheme.{0}} (b : Xb ⟶ C.pt) (P : Xb ⟶ X)
    (H : IsPullback P b g p)
    (i : I) (V : (E.obj i).left.Etale) [CompactSpace V.left] [QuasiSeparatedSpace V.left]
    (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (l : Over i)
    (x : Ext (WeilConjectures.Etale.freeSheaf (Scheme.smallEtaleTopology X)
      ((FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l))) G q) :
    (WeilConjectures.TraceFormula.Glue.rawLan_relHMate H q G).app (op (WeilConjectures.Etale.ProLim.limObj (c := C) i V))
      ((WeilConjectures.Etale.ProLim.lanObjIso hc p hp i V (WeilConjectures.Etale.relHPre g q G)).inv
        (colimit.ι (WeilConjectures.Etale.ProLim.stageF (c := C) p hp i V (WeilConjectures.Etale.relHPre g q G)) (op l) x)) =
    (WeilConjectures.Etale.relHPre b q ((FiniteFields.Etale.smallEtalePullback P).obj G)).map
      (WeilConjectures.Etale.ProLim.canon (c := C) p hp i V l).op
      (WeilConjectures.Etale.relHBaseChange H q G (WeilConjectures.Etale.ProLim.stageObj i V l) x) := by sorry
