-- Prove2me | Theorems.hex_b8.hex_eb.Thm_WeilConjectures_PoincareDuality_fundamental_lemma_curve_prime
-- name    : WeilConjectures.PoincareDuality.fundamental_lemma_curve_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:38.813066+00:00
-- url     : https://prove2.me/theorems/b8eb2606-b2e5-5be4-8c51-2e780b292d6c
-- title:
--   The fundamental lemma for curves
-- statement:
--   `FundamentalLemma ℓ d`: for $X$ proper and locally projective over an algebraically closed field with open $U$ smooth of dimension $d$, every étale $V\to U$ and closed point $v$ of $V$ have an affine étale neighbourhood $W\to V$ on which the maps induced on compactly supported cohomology $H^q_c$ of the generator sheaves $j_!\Lambda_\nu$ vanish for $q\neq2d$. `FundamentalLemma ℓ 1` holds.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Fundamental Lemma 1.14, p. 145 (PDF p. 161), proof pp. 146–149 (PDF pp. 162–165). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_9c.Def_WeilConjectures_PoincareDuality_RelDuality

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]
set_option maxHeartbeats 400000

theorem WeilConjectures.PoincareDuality.fundamental_lemma_curve_prime : FundamentalLemma ℓ 1 := by sorry
