-- Prove2me | Theorems.hex_59.hex_30.Thm_Prove2MeBKSPackingCutoff_delayed_divergence
-- name    : Prove2MeBKSPackingCutoff.delayed_divergence
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:01.041622+00:00
-- url     : https://prove2.me/theorems/5930f85d-5be1-5bda-91cd-9c230ab8a427
-- title:
--   Agreement through L and exact divergence at L+1
-- statement:
--   For every L≥2 there are two permutations of length K=3L+1 having admissible overlap K−3, with packing counts C_j² for 1≤j≤L. At j=L+1, their counts are respectively C_(L+1)²+C_L² and C_(L+1)². [Original source](https://arxiv.org/html/2610.29846v1#S7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/blitvic-kammoun-steingrimsson-packing-cutoff/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/blitvic-kammoun-steingrimsson-packing-cutoff/AUDIT.md)
-- source:
--   Blitvić–Kammoun–Steingrímsson, Part I, §7 item 8 and Definition 2.6, https://arxiv.org/html/2610.29846v1#S7

import Definitions.hex_06.hex_98.Def_Prove2MeBKSPackingCutoff

open Prove2MeBKSPackingCutoff

open scoped BigOperators

theorem Prove2MeBKSPackingCutoff.delayed_divergence (L : ℕ) (hL : 2 ≤ L) :
    let K := 3*L+1
    ∃ P Q : Equiv.Perm (Fin K), Admissible P 3 ∧ Admissible Q 3 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ L → packCount P 3 j=(catalan j)^2 ∧ packCount Q 3 j=(catalan j)^2) ∧
      packCount P 3 (L+1)=(catalan (L+1))^2+(catalan L)^2 ∧
      packCount Q 3 (L+1)=(catalan (L+1))^2 := by sorry
