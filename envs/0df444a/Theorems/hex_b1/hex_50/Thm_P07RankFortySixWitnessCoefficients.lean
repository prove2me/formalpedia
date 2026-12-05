-- Prove2me | Theorems.hex_b1.hex_50.Thm_P07RankFortySixWitnessCoefficients
-- name    : P07RankFortySixWitnessCoefficients
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:29:27.287709+00:00
-- url     : https://prove2.me/theorems/b15043fb-bff4-5c89-aa1d-d2ee3dd215d5
-- title:
--   Multiplication coefficients and effective dimension for a specified eight-variable quartic
-- statement:
--   For the quartic with squarefree term masks $15,108,114,149,154,198,212,225,240$ in the eight-variable square-zero algebra over $\mathbb F_2$, the matrix $M$ equals the stated multiplication-coefficient sum. Its complementary dual four-form has contraction rank eight. This theorem is a component of the explicit rank-46 witness, not the full P07 rank spectrum.
--
--   **Formalization note.** The Lean doc comment for `witness46Terms` incorrectly says “three monomials” and “recorded”: this newly constructed witness has 9 monomials, as listed in the definition. The formal definition and proof are unchanged.
-- source:
--   New explicit witness independently generated for the P07 rank-spectrum study; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_7d.hex_cb.Def_P07Effective8Rank46

theorem P07RankFortySixWitnessCoefficients :
  (∀ i j : Fin 256, P07MaxWitness.M i j =
      (if Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val then 1 else 0) +
      (if Nat.land j.val 108 = 0 ∧ Nat.lor j.val 108 = i.val then 1 else 0) +
      (if Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val then 1 else 0) +
      (if Nat.land j.val 149 = 0 ∧ Nat.lor j.val 149 = i.val then 1 else 0) +
      (if Nat.land j.val 154 = 0 ∧ Nat.lor j.val 154 = i.val then 1 else 0) +
      (if Nat.land j.val 198 = 0 ∧ Nat.lor j.val 198 = i.val then 1 else 0) +
      (if Nat.land j.val 212 = 0 ∧ Nat.lor j.val 212 = i.val then 1 else 0) +
      (if Nat.land j.val 225 = 0 ∧ Nat.lor j.val 225 = i.val then 1 else 0) +
      (if Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val then 1 else 0)) ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses46.witness46ContractionLinear) = 8 := by sorry
