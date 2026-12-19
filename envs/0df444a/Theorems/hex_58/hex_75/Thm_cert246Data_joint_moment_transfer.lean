-- Prove2me | Theorems.hex_58.hex_75.Thm_cert246Data_joint_moment_transfer
-- name    : cert246Data.joint_moment_transfer
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:55:12.328492+00:00
-- url     : https://prove2.me/theorems/58751838-0abf-5869-85f7-7c882757e813
-- title:
--   Simultaneous one-sided S₁ and S₂ estimates with arbitrarily small normalized errors
-- statement:
--   Suppose that for every positive tolerance the marginal main term can be approximated from below and the two moments have simultaneous one-sided bounds at a common positive scale with errors of order $1/D_0(N)$. Then for every $\eta>0$ and all sufficiently large $N$, each compatible residue admits common coefficients and scale $c>0$ with $S_1<c(I+\eta)$ and $S_2>c(J-\eta)$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Gap246/Endgame/Witness.lean and Sieve/PermissibleSupport/FunctionD0.lean. Adapted to transfer both one-sided estimates separately.

import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open PrimeGaps Finset
open scoped PrimeGaps.sieveModulus

theorem cert246Data.joint_moment_transfer {k : ℕ} (h : Fin k → ℕ) (I J : ℝ)
    (raw : ∀ τ : ℝ, 0 < τ → ∃ L A B N₀ : ℝ, J - τ < L ∧
      ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ v : ZMod (W N),
        (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
        ∃ (l : (Fin k → ℕ) → ℝ) (c : ℝ), 0 < c ∧
          S₁ h l N v ≤ c * I + A * c / D₀ (N : ℝ) ∧
          c * L - B * c / D₀ (N : ℝ) ≤ S₂ h l N v)
    (η : ℝ) (hη : 0 < η) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ v : ZMod (W N),
      (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      ∃ (l : (Fin k → ℕ) → ℝ) (c : ℝ), 0 < c ∧
        S₁ h l N v < c * (I + η) ∧ c * (J - η) < S₂ h l N v := by sorry
