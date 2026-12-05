-- Prove2me | Theorems.hex_a6.hex_9b.Thm_WeilConjectures_PoincareDuality_hcMap_transport_of_finite
-- name    : WeilConjectures.PoincareDuality.hcMap_transport_of_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:55:17.688006+00:00
-- url     : https://prove2.me/theorems/a69bd007-e4f2-5d2a-98cf-512b9a0ac14e
-- title:
--   Vanishing of compactly supported maps transported along a finite map
-- statement:
--   Here, for étale $j:V\to U$, `shriekGen ℓ j ν` $=j_!\Lambda_\nu$ is the generator sheaf with $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, and `shriekGenMap` the map $j'_!\Lambda_\nu\to j_!\Lambda_\nu$ induced by $h:V'\to V$. If, on a compactification $C\setminus D\cong V_1$ with a finite $f:C\to X$, the map on $H^r_c$ of generator sheaves along $h$ vanishes, then so does the corresponding map on $X$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (ℓ : ℕ) [Fact ℓ.Prime]
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

theorem WeilConjectures.PoincareDuality.hcMap_transport_of_finite {Xb Zc V V₁ W C D : Scheme.{0}} (i : Zc ⟶ Xb)
    [IsClosedImmersion i] (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j]
    (h₁ : V₁ ⟶ V) [IsOpenImmersion h₁] (iD : D ⟶ C) [IsClosedImmersion iD]
    (e : V₁ ⟶ (openCompl iD).toScheme) [IsIso e] (f : C ⟶ Xb) [IsFinite f]
    (hf : e ≫ jCompl iD ≫ f = h₁ ≫ j ≫ jCompl i) (h : W ⟶ V₁) [AlgebraicGeometry.Etale h]
    (ν r : ℕ) (H : hcMap iD (shriekGenMap ℓ e h ν) r = 0) :
    hcMap i (shriekGenMap ℓ (h₁ ≫ j) h ν) r = 0 := by sorry
