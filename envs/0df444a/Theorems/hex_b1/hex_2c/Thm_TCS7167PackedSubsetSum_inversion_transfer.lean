-- Prove2me | Theorems.hex_b1.hex_2c.Thm_TCS7167PackedSubsetSum_inversion_transfer
-- name    : TCS7167PackedSubsetSum.inversion_transfer
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T06:41:34.22548+00:00
-- url     : https://prove2.me/theorems/b12c583e-82e7-534b-8185-2f5854a438a7
-- title:
--   Any-preimage inversion versus planted recovery for packed modular subset sum
-- statement:
--   For every bit length $N$ and every randomized Atlas sampler, its probability of returning any preimage of the candidate on a uniformly random word is at most its probability of recovering the original selector from the structured challenge plus $2^{-k}$. Here $k$ is the largest fitting level. The error function is negligible in $N$. The bound includes unbounded samplers, all padding lengths, and preimages of arbitrary lengths.
-- source:
--   R. Impagliazzo and M. Naor, Efficient Cryptographic Schemes Provably as Secure as Subset Sum, §1.1, Definition 1.1 and Proposition 1.1(1), pp. 3–5 of https://www.wisdom.weizmann.ac.il/~naor/PAPERS/subset.pdf#page=4. The all-length encoding, k²+k bit schedule, and Atlas recovery game are specializations for TCS-7167. The paper treats hardness as an assumption.

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum
open Atlas500.B TCS7167PackedSubsetSum

theorem TCS7167PackedSubsetSum.inversion_transfer :
    negligible (fun N => 1 / (2:ℝ)^level N) ∧
    ∀ (I : Sampler Word Word) (N : ℕ),
      dollars N (fun w =>
        let y := candidate (List.ofFn w)
        mean I id (tuple [unary N, y, []]) (fun z => indicator (candidate z = y))) ≤
      recovery I N + 1 / (2:ℝ)^level N := by sorry
