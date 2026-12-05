-- Prove2me | Theorems.hex_4e.hex_82.Thm_WeilConjectures_Etale_isLocalization_atPrime_of_eq
-- name    : WeilConjectures.Etale.isLocalization_atPrime_of_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:35.143626+00:00
-- url     : https://prove2.me/theorems/4e826cfd-80aa-5c8e-a6c7-0e4b4bfa62cc
-- title:
--   Localization at equal primes
-- statement:
--   If $P=\mathfrak m$ are prime ideals of $R$ and $T$ is the localization of $R$ at $P$, then $T$ is the localization of $R$ at $\mathfrak m$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing

theorem WeilConjectures.Etale.isLocalization_atPrime_of_eq {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (P m : Ideal R) [hP : P.IsPrime] [hm : m.IsPrime] (h : P = m)
    (hT : IsLocalization.AtPrime T P) : IsLocalization.AtPrime T m := by sorry
