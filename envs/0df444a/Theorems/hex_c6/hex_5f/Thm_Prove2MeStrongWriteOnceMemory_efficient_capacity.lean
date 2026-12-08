-- Prove2me | Theorems.hex_c6.hex_5f.Thm_Prove2MeStrongWriteOnceMemory_efficient_capacity
-- name    : Prove2MeStrongWriteOnceMemory.efficient_capacity
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:14.699983+00:00
-- url     : https://prove2.me/theorems/c65ffac6-57a6-5d18-89ed-2db95ac1e9eb
-- title:
--   Uniform polynomial-time encoding and decoding with the optimal leading rate
-- statement:
--   There is one deterministic polynomial-time family for all legal n,S,W. The number of bits never exceeds log₂ binomial(S,W), and is zero at W=0 or W=S. For any fixed fractions 0<w_x<w_s≤1, rounding the two sizes down gives at least S H₂(W/S) minus a constant times n log₂ log₂ n / log₂ n for all sufficiently large n. [Original source](https://yaakobi.net.technion.ac.il/files/2015/11/16_RM_Rewriting_IT15.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/constant-weight-strong-wom/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/constant-weight-strong-wom/AUDIT.md)
-- source:
--   En Gad–Yaakobi–Jiang–Bruck, Definition 12 and Proposition 13, p. 4216, https://yaakobi.net.technion.ac.il/files/2015/11/16_RM_Rewriting_IT15.pdf

import Definitions.hex_e4.hex_52.Def_Prove2MeStrongWriteOnceMemory

open Prove2MeStrongWriteOnceMemory

open scoped BigOperators

theorem Prove2MeStrongWriteOnceMemory.efficient_capacity :
    ∃ K : ℕ → ℕ → ℕ → ℕ,
      UniformCode K ∧
      (∀ n S W : ℕ, S ≤ n → W ≤ S →
        (K n S W : ℝ) ≤ log2 (S.choose W) ∧ (W=0 ∨ W=S → K n S W=0)) ∧
      (∀ wₛ wₓ : ℝ, 0 < wₓ → wₓ < wₛ → wₛ ≤ 1 →
        ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 16 ≤ N ∧ ∀ n : ℕ, N ≤ n →
          let S := ⌊wₛ*n⌋₊
          let W := ⌊wₓ*n⌋₊
          (S : ℝ)*entropy ((W : ℝ)/S)-C*n*log2 (log2 n)/log2 n ≤ (K n S W : ℝ)) := by sorry
