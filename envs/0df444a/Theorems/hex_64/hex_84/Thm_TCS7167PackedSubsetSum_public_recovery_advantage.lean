-- Prove2me | Theorems.hex_64.hex_84.Thm_TCS7167PackedSubsetSum_public_recovery_advantage
-- name    : TCS7167PackedSubsetSum.public_recovery_advantage
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:47:08.572588+00:00
-- url     : https://prove2.me/theorems/6484862e-828f-5a58-ab2a-ecaf0170f8fc
-- title:
--   Exact uniform-target identity and a public planted-recovery criterion
-- statement:
--   Fix the packed subset-sum challenge at each input length and validate the sampler’s returned selector against the public target. With R the exact recovery probability, P the planted-target acceptance rate and U the uniform-target acceptance rate, one has U=R/2^k and R ≤ P ≤ R+2^(−k). Public planted hardness is equivalent to negligible signed advantage P−U for every verifier of this form induced by a fast Atlas sampler.
-- source:
--   An original finite-sum identity and application to Prove2Me’s TCS7167PackedSubsetSum.planted_hard, ID 608e80d0-7743-5aa9-9a7f-7b92361aad41. Uses the modular subset-sum collision count from the previously verified packed inversion transfer; see also Impagliazzo and Naor, Efficient Cryptographic Schemes Provably as Secure as Subset Sum, section 1.1, https://www.wisdom.weizmann.ac.il/~naor/PAPERS/subset.pdf.

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum

open Atlas500.B TCS7167PackedSubsetSum

theorem TCS7167PackedSubsetSum.public_recovery_advantage :
  let check := fun (S : Sampler Word Word) (N : ℕ) (a : Weights (level N)) (t : Residue (level N)) =>
    mean S id (tuple [unary N, output N a t, []]) (fun z => indicator (value a (guess N z) = t))
  let U := fun S N => avg fun a => avg fun t => check S N a t
  let P := fun S N => avg fun x => avg fun a => check S N a (value a x)
  (∀ S N, U S N = recovery S N / (2:ℝ)^(level N) ∧
    recovery S N ≤ P S N ∧ P S N ≤ recovery S N + 1/(2:ℝ)^(level N)) ∧
  (PlantedHard ↔ ∀ S : Sampler Word Word, fastSampler id id S →
    negligible (fun N => P S N - U S N)) := by sorry
