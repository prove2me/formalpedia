-- Prove2me | Theorems.hex_88.hex_22.Thm_WeilConjectures_Etale_CohPb_pbExt_comp
-- name    : WeilConjectures.Etale.CohPb.pbExt_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:56.359247+00:00
-- url     : https://prove2.me/theorems/8822cf13-ad51-5eb4-b5f1-86d81515264d
-- title:
--   Pullback of étale cohomology classes is functorial for composition
-- statement:
--   For morphisms of schemes $A\xrightarrow{a}B\xrightarrow{b}C$, an abelian sheaf $G$ on $C_{ét}$, an étale $C$-scheme $W$ and $q\ge 0$, pulling a class $x\in\operatorname{Ext}^q(\mathbb Z[W],G)$ back along the composite $b\circ a$ agrees with pulling it back along $b$ and then along $a$, up to the canonical identifications: the base change isomorphism `bcComp` on $W$ (applied to free sheaves) and the isomorphism $(b\circ a)^{*}\cong a^{*}b^{*}$ at $G$.
-- source:
--   Auxiliary result of this formalization (bookkeeping of canonical isomorphisms), no specific source.  Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.CohPb
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {A B C : Scheme.{u}}

theorem WeilConjectures.Etale.CohPb.pbExt_comp (a : A ⟶ B) (b : B ⟶ C) (q : ℕ) (G : SmallEtaleAbelianSheaf C) (W : C.Etale)
    x : pbExt (a ≫ b) q G W x =
      (Ext.mk₀ ((freeSheafFunctor _).map ((bcComp a b).hom.app W))).comp
        ((pbExt a q _ _ (pbExt b q G W x)).comp
          (Ext.mk₀ ((smallEtalePullbackComp a b).inv.app G)) (add_zero q)) (zero_add q) := by sorry
