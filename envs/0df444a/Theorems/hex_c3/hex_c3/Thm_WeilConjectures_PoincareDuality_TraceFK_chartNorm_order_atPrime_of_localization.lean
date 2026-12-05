-- Prove2me | Theorems.hex_c3.hex_c3.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_order_atPrime_of_localization
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNorm_order_atPrime_of_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:54.522153+00:00
-- url     : https://prove2.me/theorems/c3c3fb16-db96-5fdc-813b-7d08b73f7ef9
-- title:
--   Orders of norms after localization
-- statement:
--   Let $B/A$ be an extension of Dedekind domains with fraction fields $L/K$. If localizing $B$ at the complement of $p$ is injective, then for $x\in L^\times$, $v_p(N_{L/K}x)=\sum_{q\mid p}f(q/p)\,v_q(x)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open Ideal IsDedekindDomain IsLocalRing
open scoped nonZeroDivisors
variable {A B K L R T : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
  [Algebra B L] [IsFractionRing B L]
  (p : HeightOneSpectrum A)
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra A R]
  [IsLocalization.AtPrime R p.asIdeal] [Algebra R K] [IsFractionRing R K]
  [IsScalarTower A R K]
  [CommRing T] [IsDedekindDomain T] [Algebra B T]
  [IsLocalization (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl) T]
  [Algebra A T] [Algebra R T] [IsScalarTower A B T] [IsScalarTower A R T]
  [Module.Finite R T] [Module.Free R T] [Module.IsTorsionFree R T]
  [Algebra T L] [IsFractionRing T L] [IsScalarTower B T L]
  [Algebra R L] [IsScalarTower R K L] [IsScalarTower R T L]
  [IsLocalization (Algebra.algebraMapSubmonoid T R⁰) L]
include R T

theorem WeilConjectures.PoincareDuality.TraceFK.chartNorm_order_atPrime_of_localization
    (hM : Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl ≤ B⁰) (x : Lˣ) :
    finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) x) =
      ∑ᶠ q : {q : HeightOneSpectrum B // q.asIdeal.LiesOver p.asIdeal},
        (q.1.asIdeal.inertiaDeg A : ℤ) * finiteExtensionOrder q.1 x := by sorry
