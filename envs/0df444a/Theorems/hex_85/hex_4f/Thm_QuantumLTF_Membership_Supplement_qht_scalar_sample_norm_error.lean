-- Prove2me | Theorems.hex_85.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_scalar_sample_norm_error
-- name    : QuantumLTF.Membership.Supplement.qht_scalar_sample_norm_error
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T18:48:53.748479+00:00
-- url     : https://prove2.me/theorems/854f8d75-3396-5d8e-9343-02bddd8f028d
-- title:
--   Two-sided sampled Hermite norm estimate
-- statement:
--   On the centered grid of $2^q$ points, the squared norm of the sampled normalized Gaussian Hermite wave of degree $k$ differs from one by at most a universal constant times $(k+2)/2^q$. Here $q$ is any positive integer. The lower bound controls real overlap when a circuit prepares the normalized version of the sampled state.
-- source:
--   Hermite state normalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
open QuantumLTF.Example

theorem QuantumLTF.Membership.Supplement.qht_scalar_sample_norm_error (q k : ℕ) (hq : 0 < q) :
    |‖discreteHermiteKet q k‖^2 - 1| ≤
      (64*Real.pi+16/Real.pi)*((k:ℝ)+2)/(2:ℝ)^q := by sorry
