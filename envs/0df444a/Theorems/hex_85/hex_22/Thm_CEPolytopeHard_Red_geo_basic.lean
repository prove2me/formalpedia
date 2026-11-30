-- Prove2me | Theorems.hex_85.hex_22.Thm_CEPolytopeHard_Red_geo_basic
-- name    : CEPolytopeHard.Red.geo_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:38.293626+00:00
-- url     : https://prove2.me/theorems/8522ed42-ca5d-57cf-88cc-9190bc74ad83
-- title:
--   Basic facts on the geometric mixture $P(t)=t(I-(1-t)P)^{-1}$
-- statement:
--   Let $P$ be a $k\times k$ stochastic matrix and $0<t\le 1$. Then $I-(1-t)P$ is invertible and the geometric mixture
--   $$P(t)=t\,(I-(1-t)P)^{-1}=\mathbb E_{a\sim \mathrm{Geo}(t)}P^a$$
--   satisfies:
--   1. $P(t)(I-(1-t)P)=(I-(1-t)P)P(t)=tI$;
--   2. $P(t)P=PP(t)$;
--   3. $P(t)$ is stochastic;
--   4. every stationary distribution $\mu$ of $P$ is stationary for $P(t)$;
--   5. $P(1)=I$.
--
--   These facts underlie the entropy and variance arguments of Section 3.2 and the construction of a fixed set from a correlated equilibrium.
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), Section 3.2, p.15 (definition of P(t)) and Lemma 3.7, p.15

import Mathlib
import Definitions.hex_39.hex_db.Def_CEPolytopeHard_IsStochastic
import Definitions.hex_53.hex_50.Def_CEPolytopeHard_geo

set_option autoImplicit false

namespace CEPolytopeHard.Red

/-- **Basic facts on the geometric mixture `P(t) = t(I − (1 − t)P)^{−1}`** (Anagnostides–Daskalakis–
Farina–Golowich–Sandholm–Zhang, *The Complexity of Correlated Equilibria Beyond Normal-Form Games*,
arXiv:2605.17665, Section 3.2, p.15: "P(t) := E_{a∼Geo(t)} P^a = t ∑_{a≥0} (1 − t)^a P^a =
t(I − (1 − t)P)^{−1}"). For a stochastic matrix `P` and `0 < t ≤ 1`: `I − (1 − t)P` is invertible,
`P(t)` is its scaled inverse on both sides, commutes with `P`, is stochastic, and every stationary
distribution of `P` is stationary for `P(t)`; moreover `P(1) = I`. -/
theorem geo_basic {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsUnit (1 - (1 - t) • P) ∧
    geo P t * (1 - (1 - t) • P) = t • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    (1 - (1 - t) • P) * geo P t = t • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    geo P t * P = P * geo P t ∧
    IsStochastic (geo P t) ∧
    (∀ μ : Fin k → ℝ, IsStationary P μ → IsStationary (geo P t) μ) ∧
    geo P 1 = 1 := by sorry

end CEPolytopeHard.Red
