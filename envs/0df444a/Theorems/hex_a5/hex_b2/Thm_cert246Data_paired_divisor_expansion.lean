-- Prove2me | Theorems.hex_a5.hex_b2.Thm_cert246Data_paired_divisor_expansion
-- name    : cert246Data.paired_divisor_expansion
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:59:52.933473+00:00
-- url     : https://prove2.me/theorems/a5b27823-2339-56b9-91e3-343967d72170
-- title:
--   Exact S₁ and S₂ expansions over ordered divisor pairs
-- statement:
--   For every finitely supported real coefficient function on divisor tuples, both sieve moments are quadratic forms with the same coefficients. For a pair of tuples, retain the integers in the original residue window divisible after each shift by the corresponding least common multiple. The first kernel counts those integers. The second sums their numbers of prime shifts.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/Sieve sums in PrimeGapsTheory. Finite support expansion for both moments with one common window.

import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
open PrimeGaps Finset
open scoped PrimeGaps.sieveModulus

theorem cert246Data.paired_divisor_expansion {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ)
    (D : Finset (Fin k → ℕ)) (hl : ∀ d, d ∉ D → l d = 0)
    (N : ℕ) (v : ZMod (W N)) :
    let X := (Ioc N (2*N)).filter (fun n : ℕ => (n : ZMod (W N)) = v)
    let Y := fun d e : Fin k → ℕ => X.filter (fun n => ∀ i, Nat.lcm (d i) (e i) ∣ n + h i)
    S₁ h l N v = ∑ d ∈ D, ∑ e ∈ D, l d * l e * ((Y d e).card : ℝ) ∧
    S₂ h l N v = ∑ d ∈ D, ∑ e ∈ D, l d * l e *
      ∑ n ∈ Y d e, ((univ.filter fun i => (n + h i).Prime).card : ℝ) := by sorry
