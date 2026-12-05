-- Prove2me | Theorems.hex_9c.hex_86.Thm_WeilConjectures_PoincareDuality_TraceFK_chartHeightOneMap_inertiaDeg
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartHeightOneMap_inertiaDeg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:10:07.659161+00:00
-- url     : https://prove2.me/theorems/9c866bc5-47b7-5ffb-88f7-fd69e6132ebf
-- title:
--   Inertia degrees are unchanged by localization
-- statement:
--   For $q$ above $p$, the inertia degree of the prime of $B_p$ above $q$ over $A_p$ equals $f(q/p)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_df.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalPrimesOver

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open Ideal IsDedekindDomain IsLocalRing
open scoped nonZeroDivisors
variable {A B T : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  (p : HeightOneSpectrum A)
variable [CommRing T] [IsDedekindDomain T] [Algebra B T]
  [IsLocalization (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl) T]
variable {Aₚ : Type*} [CommRing Aₚ] [Algebra A Aₚ]
  [IsLocalization.AtPrime Aₚ p.asIdeal] [IsLocalRing Aₚ]
  [Algebra Aₚ T] [Algebra A T] [IsScalarTower A B T] [IsScalarTower A Aₚ T]

theorem WeilConjectures.PoincareDuality.TraceFK.chartHeightOneMap_inertiaDeg
    (hM : Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl ≤ B⁰)
    (q : HeightOneSpectrum B) (hq : q.asIdeal.LiesOver p.asIdeal) :
    (chartHeightOneMap (T := T) (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl)
      hM q ((chartPrimeCompl_disjoint_iff p q).mpr hq)).asIdeal.inertiaDeg Aₚ =
        q.asIdeal.inertiaDeg A := by sorry
