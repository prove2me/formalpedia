-- Prove2me | Theorems.hex_bf.hex_49.Thm_Prove2MeHornakWozniakAVD_admissible_four_arms
-- name    : Prove2MeHornakWozniakAVD.admissible_four_arms
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:43:56.955459+00:00
-- url     : https://prove2.me/theorems/bf49c70c-ff5a-5e21-85d6-0d7961e787d3
-- title:
--   The additional one-edge arm preserves decomposability under the two tests
-- statement:
--   For 2≤a≤b≤c, if both arm sequences (a,b,c) and (2,a,b,c) are admissible over the source modulus range, the four-arm tree realizes every prescribed positive block-size sequence summing to its order. [Original source](https://umv.science.upjs.sk/preprints/dokumenty/A3-2006.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hornak-wozniak/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hornak-wozniak/NOVELTY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HornakGroupGraph.lean)
-- source:
--   Horňák and Woźniak, both conjectures in §4 and arithmetic tests in Theorem 12, https://umv.science.upjs.sk/preprints/dokumenty/A3-2006.pdf

import Definitions.hex_36.hex_e5.Def_Prove2MeHornakWozniakAVD

open Prove2MeHornakWozniakAVD

open scoped BigOperators

theorem Prove2MeHornakWozniakAVD.admissible_four_arms (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H₃ : Admissible ![a,b,c] (a+b-2)) (H₄ : Admissible ![2,a,b,c] (a+b-2)) :
    AVD ![2,a,b,c] := by sorry
