-- Prove2me | Theorems.hex_94.hex_7d.Thm_Noncomputability_Advances_overlap_maximum
-- name    : Noncomputability.Advances.overlap_maximum
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:14:00.563864+00:00
-- url     : https://prove2.me/theorems/947de76d-1a9f-5a47-a13e-e0e002837213
-- title:
--   Attainment of the rank-constrained projection overlap
-- statement:
--   Let $N$ be a finite-dimensional channel. Fix a real $R$ and an integer $n\ge1$, and put $K_n=2^{\max(0,\lfloor nR\rfloor)}$. Write $\Pi$ for the range projection of a Stinespring isometry. Let $\omega_n(R)$ be the supremum over pure inputs of the sum of the $K_n$ largest eigenvalues of the output of $N^{\otimes n}$, padding the spectrum by zeros.
--
--   Then
--
--   $$
--   \omega_n(R)=
--   \max_{\|\phi\|=1,\ \operatorname{SR}(\phi)\le K_n}
--   \|\Pi^{\otimes n}\phi\|^2.
--   $$
--
--   The Schmidt rank is taken across all output registers versus all environment registers. Thus the variational problem has an optimizer even when the trial vector is entangled across uses.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, lines 1931–1964.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo
open scoped Matrix

theorem Noncomputability.Advances.overlap_maximum (T : Channel) (R : ℝ) (n : ℕ) :
    IsGreatest {x : ℝ | ∃ y : PairWords (Fin T.output) (Fin T.env) (n+1) → ℂ,
      (∑ i, Complex.normSq (y i)) = 1 ∧
      (Matrix.of fun i j => y (i,j)).rank ≤ rankBudget R n ∧
      x = ∑ i, Complex.normSq ((wordMatrix (fun _ =>
        (let V : Matrix (Fin T.output × Fin T.env) (Fin T.input) ℂ :=
          Matrix.of fun p j => T.kraus.kraus p.2 p.1 j
         V * Vᴴ)) *ᵥ y) i)} (overlap T R n) := by sorry
