-- Prove2me | Theorems.hex_d1.hex_86.Thm_WeilConjectures_PoincareDuality_TraceFK_chart_quasiFiniteAt_of_zeroDim_fibre
-- name    : WeilConjectures.PoincareDuality.TraceFK.chart_quasiFiniteAt_of_zeroDim_fibre
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:38.774755+00:00
-- url     : https://prove2.me/theorems/d186d992-3fdd-513b-af5c-5308f2e55330
-- title:
--   A finite type algebra is quasi-finite at a closed point isolated in its fibre
-- statement:
--   Let $B$ be a finite type $A$-algebra and $x$ a closed point of $\operatorname{Spec}B$ whose local ring in its fibre over $\operatorname{Spec}A$ has dimension $0$. Then $B$ is quasi-finite over $A$ at $x$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Set IsLocalRing

theorem WeilConjectures.PoincareDuality.TraceFK.chart_quasiFiniteAt_of_zeroDim_fibre {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (x : PrimeSpectrum B) (hx : IsClosed ({x} : Set (PrimeSpectrum B)))
    (hzero : Ring.KrullDimLE 0 (Localization.AtPrime
      ((PrimeSpectrum.preimageHomeomorphFiber A B (x.comap (algebraMap A B))) ⟨x, rfl⟩).asIdeal)) :
    Algebra.QuasiFiniteAt A x.asIdeal := by sorry
