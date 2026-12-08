-- Prove2me | Theorems.hex_af.hex_38.Thm_Prove2MeHornakWozniakAVD_admissible_tripods
-- name    : Prove2MeHornakWozniakAVD.admissible_tripods
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:43:32.451261+00:00
-- url     : https://prove2.me/theorems/af38fdcd-cdbc-50ce-b4a3-6d4f188f3eee
-- title:
--   Every admissible tripod realizes every positive partition of its order
-- statement:
--   For ordered arm sizes 2≤a≤b≤c, each counting the common center, the source tests imply every prescribed sequence of positive block sizes summing to the order is realized by a connected vertex partition. [Original source](https://umv.science.upjs.sk/preprints/dokumenty/A3-2006.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hornak-wozniak/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hornak-wozniak/NOVELTY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HornakGroupGraph.lean)
-- source:
--   Horňák and Woźniak, both conjectures in §4 and arithmetic tests in Theorem 12, https://umv.science.upjs.sk/preprints/dokumenty/A3-2006.pdf

import Definitions.hex_36.hex_e5.Def_Prove2MeHornakWozniakAVD

open Prove2MeHornakWozniakAVD

open scoped BigOperators

theorem Prove2MeHornakWozniakAVD.admissible_tripods (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H : Admissible ![a,b,c] (a+b-2)) :
    AVD ![a,b,c] := by sorry
