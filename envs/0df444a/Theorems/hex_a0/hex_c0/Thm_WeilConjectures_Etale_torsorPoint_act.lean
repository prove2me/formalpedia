-- Prove2me | Theorems.hex_a0.hex_c0.Thm_WeilConjectures_Etale_torsorPoint_act
-- name    : WeilConjectures.Etale.torsorPoint_act
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:57.168812+00:00
-- url     : https://prove2.me/theorems/a0c0c7f3-ce3a-5131-b6a8-125f6bce1167
-- title:
--   `torsorPoint` and the action
-- statement:
--   For a finite étale $M$-torsor $P$ over $\operatorname{Spec}S$ with $P$ affine, $\varphi:\Gamma(P,\mathcal O)\to\Omega$ and $m\in M$, `torsorPoint P φ` followed by the action of $m$ is `torsorPoint` of $\varphi$ composed with the ring map of that action.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_85.Def_WeilConjectures_Etale_TorsorRingSimplyTransitiveDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra
variable {S : Type} [CommRing S] {M : Type*} [AddCommGroup M]

theorem WeilConjectures.Etale.torsorPoint_act (P : FEtTorsor (Spec (.of S)) M) [IsAffine P.E] {Ω : Type} [CommRing Ω]
    (φ : Γ(P.E, ⊤) →+* Ω) (m : M) :
    torsorPoint P φ ≫ P.act m = torsorPoint P (φ.comp (P.act m).appTop.hom) := by sorry
