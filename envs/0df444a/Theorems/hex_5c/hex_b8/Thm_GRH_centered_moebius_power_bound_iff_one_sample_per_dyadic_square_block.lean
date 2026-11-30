-- Prove2me | Theorems.hex_5c.hex_b8.Thm_GRH_centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block
-- name    : GRH.centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T14:27:40.422352+00:00
-- url     : https://prove2.me/theorems/5cb8dc52-a859-486d-b1ac-6309be44f966
-- title:
--   One arithmetic sample per block characterizes centered Möbius power cancellation
-- statement:
--   Fix a nonzero q, any residue a and 1/2≤σ≤1. A bound K(N+1)^σ on the absolute centered sum at every N holds exactly when every width-D block in each dyadic root interval [A,2A) contains an integer v with |M_a(v²)+(v Hq(v))²/q|≤C(v²+1)^σ. Here A=2^j, D=min(A,q floor(A^(2σ−1))), M_a is the residue-class Möbius prefix and Hq is the reduced harmonic sum. One C works for every block.
-- source:
--   Masullo Riemann hypothesis specialization. The assigned centered Möbius estimate is https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 . This sharpens the earlier all-square residual criterion https://prove2.me/theorems/b1cc026b-b5ab-5744-b1e2-eaee7b654e01 .

import Definitions.hex_89.hex_6f.Def_GRH_OneSidedMoebius

theorem GRH.centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block (q : ℕ) [NeZero q] (a : ZMod q) (σ : ℝ)
    (hhalf : (1/2:ℝ) ≤ σ) (hone : σ ≤ 1) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ K*((N:ℝ)+1)^σ) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j b : ℕ,
      let A : ℕ := 2^j
      let D : ℕ := min A (q * ⌊(A:ℝ)^(2*σ-1)⌋₊)
      A+b*D < 2*A → ∃ v : ℕ, A+b*D ≤ v ∧ v < min (2*A) (A+(b+1)*D) ∧
        |GRH.OneSidedMoebius.residue a (v^2) + ((v:ℝ)*GRH.reducedMoebiusHarmonic q v)^2/q| ≤
          C*((v:ℝ)^2+1)^σ := by sorry
