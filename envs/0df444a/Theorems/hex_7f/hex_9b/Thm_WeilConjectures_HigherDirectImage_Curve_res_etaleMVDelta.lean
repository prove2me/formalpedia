-- Prove2me | Theorems.hex_7f.hex_9b.Thm_WeilConjectures_HigherDirectImage_Curve_res_etaleMVDelta
-- name    : WeilConjectures.HigherDirectImage.Curve.res_etaleMVDelta
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:27.706658+00:00
-- url     : https://prove2.me/theorems/7f9b2e95-c72f-546e-88ba-b16a365cbdff
-- title:
--   Restriction of the Mayer–Vietoris boundary
-- statement:
--   Let $a:A\to B$, $U,V$ a cover of $B$ and $U',V'$ a cover of $A$ (by étale monomorphisms) with compatible maps $w:U'\times_AV'\to(U\times_BV)\times_BA$. For $y\in\operatorname{Ext}^q(\mathbb Z[U\times_BV],G)$, $\mathrm{res}_a(\delta_{MV}(y))=\delta'_{MV}(w^*a^\sharp y)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 50.2 (tag 0EYK), relative Mayer–Vietoris, p. 73. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_dd.hex_12.Def_WeilConjectures_Etale_MayerVietorisEtaleComplement

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {A B : Scheme.{u}} (a : A ⟶ B) (U V : B.Etale) (U' V' : A.Etale)
  (u : U' ⟶ (smallEtaleBaseChange a).obj U) (v : V' ⟶ (smallEtaleBaseChange a).obj V)
  (w : etaleInter U' V' ⟶ (smallEtaleBaseChange a).obj (etaleInter U V))
  (hu : pullback.fst (toTermObj U') (toTermObj V') ≫ u =
    w ≫ (smallEtaleBaseChange a).map (pullback.fst (toTermObj U) (toTermObj V)))
  (hv : pullback.snd (toTermObj U') (toTermObj V') ≫ v =
    w ≫ (smallEtaleBaseChange a).map (pullback.snd (toTermObj U) (toTermObj V)))
variable [Mono U.hom] [Mono V.hom] [Mono U'.hom] [Mono V'.hom]
  (hUV : Set.range U.hom ∪ Set.range V.hom = Set.univ)
  (hUV' : Set.range U'.hom ∪ Set.range V'.hom = Set.univ)
include hu hv

theorem WeilConjectures.HigherDirectImage.Curve.res_etaleMVDelta (G : SmallEtaleAbelianSheaf B) (q : ℕ)
    (y : Ext (freeSheaf (smallEtaleSiteTopology B) (etaleInter U V)) G q) :
    res a G (q + 1) (etaleMVDelta U V hUV G q y) =
      etaleMVDelta U' V' hUV' _ q
        ((Ext.mk₀ ((freeSheafFunctor _).map w)).comp (CohPb.pbExt a q G _ y) (zero_add q)) := by sorry
