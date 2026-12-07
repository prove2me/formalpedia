-- Prove2me | Theorems.hex_af.hex_96.Thm_QuantumLTF_Membership_Supplement_qht_discrete_chirp_eigenphase
-- name    : QuantumLTF.Membership.Supplement.qht_discrete_chirp_eigenphase
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:18:39.415739+00:00
-- url     : https://prove2.me/theorems/af96cdd0-6a27-54fc-b29e-5ee7f9ff1ea2
-- title:
--   Exponential full-state Hermite eigenphase error for discrete chirps
-- statement:
--   Apply the discrete momentum–position–momentum oscillator factorization at times up to half pi in absolute value. When the degree is bounded by the grid size to the four-ninths power, the sampled Hermite vector changes by the expected oscillator eigenphase up to an error exponentially small in the grid size. The estimate is in the full finite Euclidean space and uses the physical grid spacing from the theorem.
-- source:
--   Discrete oscillator analysis for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, and Jain et al., arXiv:2510.04929, Theorem 5

import Mathlib
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example

theorem QuantumLTF.Membership.Supplement.qht_discrete_chirp_eigenphase :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ q k : ℕ, 0 < q → (k:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
      ∀ t : ℝ, |t| ≤ Real.pi/2 →
        ‖act (section5_oscillator_chirps q (-(Real.tan (t/2))/4) (-(Real.sin t)/4))
            (discreteHermiteKet q k) -
          section5_phase (-((k:ℝ)+1/2)*t) • discreteHermiteKet q k‖ ≤
          B*Real.exp (-c*(2:ℝ)^q) := by sorry
