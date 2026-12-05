-- Prove2me | Theorems.hex_93.hex_a6.Thm_WeilConjectures_ArtinApprox_Sep_apIdeal_pairHenselization_of_perfectField
-- name    : WeilConjectures.ArtinApprox.Sep.apIdeal_pairHenselization_of_perfectField
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:19:56.782475+00:00
-- url     : https://prove2.me/theorems/93a6e212-6b96-5d6e-8a28-623994109b72
-- title:
--   Artin approximation for henselizations over a perfect field
-- statement:
--   `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. For a perfect field $K$ and a local ring $B$ essentially of finite type over $K$, the henselization $B^h$ satisfies `APIdeal` along $\mathfrak m_BB^h$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Theorem 1.10, p. 26 (Numdam PDF p. 5). M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Section 6, the case of a ground field, p. 51 (Numdam PDF p. 30). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

open WeilConjectures WeilConjectures.ArtinApprox WeilConjectures.Etale
set_option linter.style.haveILetI false
open IsLocalRing MvPolynomial
open WeilConjectures.Etale.Henselization
universe u

theorem WeilConjectures.ArtinApprox.Sep.apIdeal_pairHenselization_of_perfectField (K : Type u) [Field K] [PerfectField K]
    (B : Type u) [CommRing B] [IsLocalRing B] [Algebra K B] [Algebra.EssFiniteType K B] :
    APIdeal (pairHenselization (maximalIdeal B))
      ((maximalIdeal B).map (algebraMap B (pairHenselization (maximalIdeal B)))) := by sorry
