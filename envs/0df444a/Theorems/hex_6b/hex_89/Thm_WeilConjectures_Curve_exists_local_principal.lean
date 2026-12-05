-- Prove2me | Theorems.hex_6b.hex_89.Thm_WeilConjectures_Curve_exists_local_principal
-- name    : WeilConjectures.Curve.exists_local_principal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:19.36383+00:00
-- url     : https://prove2.me/theorems/6b894da4-5c27-59ef-940a-d2d610175f55
-- title:
--   Divisors on a Dedekind domain are locally principal
-- statement:
--   Let $B$ be a Dedekind domain with fraction field $L$, $n$ a function on height-one primes with finite support, and $P$ a prime of $B$. There are $s\notin P$ and $x\in L^\times$ with $v(x)=e^{-n(v)}$ for every height-one prime $v$ not containing $s$.
-- source:
--   Auxiliary lemma of this formalization (commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open IsDedekindDomain WithZero
variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L]

theorem WeilConjectures.Curve.exists_local_principal (T : Finset (HeightOneSpectrum B)) (n : HeightOneSpectrum B → ℤ)
    (hn : ∀ v ∉ T, n v = 0) (P : Ideal B) [hP : P.IsPrime] :
    ∃ s ∉ P, ∃ x : L, x ≠ 0 ∧
      ∀ v : HeightOneSpectrum B, s ∉ v.asIdeal → v.valuation L x = exp (-(n v)) := by sorry
