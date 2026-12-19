-- Prove2me | Theorems.hex_a4.hex_ce.Thm_Gaps246_primorial_reciprocal_totient_discrepancy
-- name    : Gaps246.primorial_reciprocal_totient_discrepancy
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:08:17.368486+00:00
-- url     : https://prove2.me/theorems/a4cef37c-6a7c-503a-a23e-6697e36adf3e
-- title:
--   Explicit reciprocal totient discrepancy after removing small primes
-- statement:
--   For integers $q\ge2$ and $X\ge1$, put $m=q\#$ and $V=(\varphi(m)/m)\log X$. The sum of $1/\varphi(n)$ over positive $n\le X$ coprime to $m$ differs from $V$ by at most $2V/q+20m$. No squarefree condition is needed.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Arithmetic/Mertens/CoprimeHarmonic (harmonic estimates), with a separate elementary prime-factor error argument. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Mathlib
open Finset Nat

theorem Gaps246.primorial_reciprocal_totient_discrepancy (q X : ℕ) (hq : 2 ≤ q) (hx : 1 ≤ X) :
    let m := primorial q
    let V := (m.totient : ℝ) / m * Real.log X
    |(∑ n ∈ Icc 1 X with n.Coprime m, 1 / (n.totient : ℝ)) - V| ≤
      2 * V / q + 20 * (m : ℝ) := by sorry
