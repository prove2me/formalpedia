-- Prove2me | Theorems.hex_4b.hex_f5.Thm_QuantumLTF_Membership_Supplement_partition_direction_copy_wires
-- name    : QuantumLTF.Membership.Supplement.partition_direction_copy_wires
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:26.707939+00:00
-- url     : https://prove2.me/theorems/4bf53500-89ce-5d13-a540-715c1c84e393
-- title:
--   Disjoint active, leading zero, and dormant direction wires
-- statement:
--   Partition the wires of the first active direction copies into their high and low bits. The remaining copies and the extra wires are disjoint from these active wires.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
open QAlgorithms

open Classical in
theorem QuantumLTF.Membership.Supplement.partition_direction_copy_wires (m k a b extra : ℕ) :
    let s := a+b
    let N := (m+k)*s
    let low (j : Fin m) (i : Fin b) : Fin (N+extra) :=
      (finProdFinEquiv ((j.castAdd k),(Fin.natAdd a i))).castAdd extra
    let high (j : Fin m) (i : Fin a) : Fin (N+extra) :=
      (finProdFinEquiv ((j.castAdd k),(i.castAdd b))).castAdd extra
    ∃ dorm : Fin (k*s) ↪ Fin (N+extra),
      (∀ j : Fin k, ∀ i : Fin s, dorm (finProdFinEquiv (j,i)) =
        (finProdFinEquiv (Fin.natAdd m j,i)).castAdd extra) ∧
      (∀ i, (dorm i).val < N) ∧
      (∀ j i, (high j i).val < N ∧ high j i ∉ Set.range dorm) ∧
      (∀ j i, low j i ∉ Set.range dorm ∧ ∀ j' i', high j' i' ≠ low j i) ∧
      ∀ p : Fin (N+extra), p.val < N →
        (∃ j i, p = high j i) ∨ (∃ j i, p = low j i) ∨ p ∈ Set.range dorm := by sorry
