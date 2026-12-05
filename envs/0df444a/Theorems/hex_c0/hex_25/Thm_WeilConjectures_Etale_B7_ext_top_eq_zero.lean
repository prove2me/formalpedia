-- Prove2me | Theorems.hex_c0.hex_25.Thm_WeilConjectures_Etale_B7_ext_top_eq_zero
-- name    : WeilConjectures.Etale.B7.ext_top_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:18.603587+00:00
-- url     : https://prove2.me/theorems/c025c9f4-c270-5f25-9d4a-3449728dc8ea
-- title:
--   Vanishing of higher cohomology with finite constant coefficients on a quotient of a nice domain
-- statement:
--   Let $R$ be an integrally closed domain whose fraction field is separably closed and which is absolutely integrally closed, $\pi:R\to S$ a surjective ring map and $M$ a finite abelian group. Then $H^{q+1}((\operatorname{Spec}S)_{ét},\underline M)=0$ for all $q\ge 0$ (as $\operatorname{Ext}^{q+1}$ out of the free sheaf on the final object).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_23.hex_9b.Def_WeilConjectures_Etale_AbsolutelyIntegrallyClosed
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_e4.hex_e2.Def_WeilConjectures_Etale_TorsorSpec

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {R K S : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K] [CommRing S]
local notation "𝕏" => Torsor.SpecR S
variable (K)
include K

theorem WeilConjectures.Etale.B7.ext_top_eq_zero (π : R →+* S) (hπ : Function.Surjective π) (hR : IsAIC R)
    (M : Ab.{u + 1}) [Finite M] (q : ℕ)
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (topEtale 𝕏)) (const 𝕏 M) (q + 1)) :
    ξ = 0 := by sorry
