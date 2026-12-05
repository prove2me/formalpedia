-- Prove2me | Theorems.hex_4c.hex_b4.Thm_WeilConjectures_Etale_Embed_lcComap_mapPB_injective
-- name    : WeilConjectures.Etale.Embed.lcComap_mapPB_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:08.949151+00:00
-- url     : https://prove2.me/theorems/4cb45855-87ad-5790-827e-cf266dac973f
-- title:
--   Locally constant functions on $\operatorname{Spec}(C\otimes_AB)$ inject into those on $\operatorname{Spec}(C\otimes_AK)$
-- statement:
--   Let $A\to C$ be smooth, $K$ an $A$-algebra and $B\subseteq K$ a subalgebra (universe $u$). Pulling back locally constant functions with values in an abelian group along $\operatorname{Spec}C\times_{\operatorname{Spec}A}\operatorname{Spec}K\to\operatorname{Spec}C\times_{\operatorname{Spec}A}\operatorname{Spec}B$ is injective.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_de.Def_WeilConjectures_Etale_SubalgebraFibreProductMap

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Embed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open HenselPair (specAlg lcComap)
universe u v
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {A C K : Type u} [CommRing A] [CommRing C] [CommRing K] [Algebra A C] [Algebra A K]
variable [Algebra.Smooth A C]

theorem WeilConjectures.Etale.Embed.lcComap_mapPB_injective {M : Type v} [AddCommGroup M] (B : Subalgebra A K) :
    Function.Injective (lcComap M (mapPB (specAlg A C) (specAlg A K) (specAlg A B) (specAlg B K)
      (specAlg_comp_specAlg B))) := by sorry
