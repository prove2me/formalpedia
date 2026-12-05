-- Prove2me | Theorems.hex_da.hex_23.Thm_WeilConjectures_Etale_range_subset_clopen_or_compl_of_constant_h0
-- name    : WeilConjectures.Etale.range_subset_clopen_or_compl_of_constant_h0
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:40.388426+00:00
-- url     : https://prove2.me/theorems/da236612-fd4e-5ae0-8e16-3c0c058daa66
-- title:
--   If pulled-back $H^0$ is constant, the image lies on one side of each clopen
-- statement:
--   Let $K$ be a field, $p:V\to\operatorname{Spec}K$, $h:W\to V$ and $A$ a nontrivial abelian group. Assume that every element of $H^0(V,A)$ pulls back along $h$ to the pullback of an element of $H^0(\operatorname{Spec}K,A)$. Then for every clopen $U\subseteq V$, the image of $h$ lies in $U$ or in its complement.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.range_subset_clopen_or_compl_of_constant_h0
    {K : Type} [Field K] {V W : Scheme.{0}}
    (p : V ⟶ Spec (.of K)) (h : W ⟶ V) (A : Ab.{1}) [Nontrivial (ToType A)]
    (hc : ∀ x : SmallEtaleCohomology V (const V A) 0,
      ∃ y : SmallEtaleCohomology (Spec (.of K)) (const _ A) 0,
        pullbackH h A 0 x = pullbackH (h ≫ p) A 0 y)
    {U : Set V} (hU : IsClopen U) : Set.range h ⊆ U ∨ Set.range h ⊆ Uᶜ := by sorry
