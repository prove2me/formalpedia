-- Prove2me | Theorems.hex_70.hex_01.Thm_WeilConjectures_PoincareDuality_hcMap_shriekGenMap_sigma_eq_zero
-- name    : WeilConjectures.PoincareDuality.hcMap_shriekGenMap_sigma_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:46:12.173529+00:00
-- url     : https://prove2.me/theorems/700124ae-bd11-5bad-924a-9f407a4e6d93
-- title:
--   Vanishing on compactly supported cohomology passes to finite disjoint unions
-- statement:
--   Let $j:V\to U$ be étale and $W_k\to V$ ($k<n$) étale. If each map $H^r_c(W_k,\Lambda_\nu)\to H^r_c(V,\Lambda_\nu)$ induced by the generator maps is zero, so is the map from the disjoint union $\coprod_kW_k$, since $j_!\Lambda$ on $\coprod_kW_k$ is the direct sum of the $j_{k!}\Lambda$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, p. 145. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

theorem WeilConjectures.PoincareDuality.hcMap_shriekGenMap_sigma_eq_zero {V : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme)
    [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0}) (hk : ∀ k, Wk k ⟶ V)
    [∀ k, Etale (hk k)] (r : ℕ) (h : ∀ k, hcMap i (shriekGenMap ℓ j (hk k) ν) r = 0) :
    hcMap i (shriekGenMap ℓ j (Sigma.desc hk) ν) r = 0 := by sorry
