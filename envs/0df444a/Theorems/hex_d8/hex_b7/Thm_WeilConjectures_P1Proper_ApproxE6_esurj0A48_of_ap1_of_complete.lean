-- Prove2me | Theorems.hex_d8.hex_b7.Thm_WeilConjectures_P1Proper_ApproxE6_esurj0A48_of_ap1_of_complete
-- name    : WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_ap1_of_complete
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:42:18.837997+00:00
-- url     : https://prove2.me/theorems/d8b79719-139a-5d83-9b04-aaf7908f6b91
-- title:
--   Order-one approximation and the complete case give the extension property
-- statement:
--   For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. Let $A$ be a noetherian local ring with the order-one approximation property along $\mathfrak m$ (Lean `AP₁Ideal`) and `CompleteCaseHyp A` (finite étale covers of $X_0$ extend to $X\times_A\hat A$). Then `ESurj0A48 A`.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, henselian Noetherian G-ring case, p. 19–20. Stacks Project, chapter Smoothing Ring Maps (chapter PDF compiled 2026-07-14), Theorem 13.1 (tag 07QY), p. 32. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_9d.Def_WeilConjectures_P1Proper_ApproxE6

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.ApproxE6
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (A : Type u) [CommRing A] [IsLocalRing A]
variable {A}
variable (A)
variable {A}

theorem WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_ap1_of_complete [IsNoetherianRing A]
    (hAP : AP₁Ideal A (maximalIdeal A)) (hC : CompleteCaseHyp A) : ESurj0A48 A := by sorry
