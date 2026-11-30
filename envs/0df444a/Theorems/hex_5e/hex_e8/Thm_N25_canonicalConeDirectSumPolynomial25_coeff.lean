-- Prove2me | Theorems.hex_5e.hex_e8.Thm_N25_canonicalConeDirectSumPolynomial25_coeff
-- name    : N25.canonicalConeDirectSumPolynomial25_coeff
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:29:22.846976+00:00
-- url     : https://prove2.me/theorems/5ee859fd-516e-4ad9-aaaa-9ed83f570b65
-- title:
--   The polynomial encoding remembers every homogeneous cone component
-- statement:
--   Let $K$ be a field, let $R=\bigoplus_{n≥0}R_n$ be the graded homogeneous coordinate ring of the canonical cone, and let $x=(x_n)$ be an element of its external direct sum. Let $Φ(x)$ be the canonical polynomial encoding and let $φ_n:R_n→L$ be the degree-$n$ fraction-piece map into the localized coefficient ring. Then $$[T^n]Φ(x)=φ_n(x_n).$$ This coefficient identity lets injectivity be checked one homogeneous degree at a time.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart
import Definitions.hex_7e.hex_d5.Def_N25_CanonicalConePolynomial

universe u
open N25
open HomogeneousLocalization DirectSum
variable (K : Type u) [Field K]

theorem N25.canonicalConeDirectSumPolynomial25_coeff (x : ⨁ n, canonicalConePiece25 K n) (n : ℕ) :
    (canonicalConeDirectSumPolynomial25 K x).coeff n = canonicalConeFractionPiece25 K n (x n) := by sorry
