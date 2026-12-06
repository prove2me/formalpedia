-- Prove2me | Theorems.hex_94.hex_59.Thm_P07PermutationPreservesPairingAndContractionRanks
-- name    : P07PermutationPreservesPairingAndContractionRanks
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T17:25:31.001002+00:00
-- url     : https://prove2.me/theorems/94592491-3427-50a1-8481-d965fae213bf
-- title:
--   Variable permutations preserve the pairing and contraction ranks of a four-form
-- statement:
--   For an arbitrary coefficient function $g$ over $\mathbb F_2$ on subsets of eight variables and any permutation of the variables, relabeling the coefficients leaves both the pair-indexed pairing matrix rank and the rank of the contraction map unchanged. The result does not assert the full P07 rank spectrum.
-- source:
--   Variable-relabeling step in the P07 four-form rank-spectrum analysis; uses the public definitions from https://prove2.me/theorems/c060ee40-a3d2-5636-a3fe-8a36de85a051.

import Definitions.hex_c3.hex_ab.Def_P07VariablePermutation

theorem P07PermutationPreservesPairingAndContractionRanks
    (g : P07FourForm.Permutation.Support → ZMod 2) (σ : Equiv.Perm (Fin 8)) :
    (P07FourForm.pairing (P07FourForm.Permutation.rename g σ)).rank = (P07FourForm.pairing g).rank ∧
    Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear
      (P07FourForm.Permutation.rename g σ))) =
      Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) := by sorry
