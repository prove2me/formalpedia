-- Prove2me | Theorems.hex_69.hex_c2.Thm_ErdosStraus242_eight_prime_layer_progressions
-- name    : ErdosStraus242.eight_prime_layer_progressions
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T13:18:19.348066+00:00
-- url     : https://prove2.me/theorems/69c21d40-42d9-5077-b9dc-0372128fa42f
-- title:
--   Eight infinite progressions of distinct Erdős–Straus decompositions
-- statement:
--   For every nonnegative integer t, each of the eight displayed arithmetic progressions admits three positive and pairwise distinct unit denominators for 4/n. Their certificates use layers 31, 43, 47, 59, 67, 71, 79, and 83.
-- source:
--   Erdős Problem 242, auxiliary to https://prove2.me/theorems/f7e287e3-3713-433d-9c0a-049b8fefb2fb.

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242
import Theorems.hex_4d.hex_43.Thm_ErdosStraus242_one_congruence_layer_certificate

theorem ErdosStraus242.eight_prime_layer_progressions (t : ℕ) :
    ErdosStraus242.IsErdosStraus (2521+286440*t) ∧
    ErdosStraus242.IsErdosStraus (252001+191110920*t) ∧
    ErdosStraus242.IsErdosStraus (270481+434280*t) ∧
    ErdosStraus242.IsErdosStraus (30241+55061160*t) ∧
    ErdosStraus242.IsErdosStraus (279721+619080*t) ∧
    ErdosStraus242.IsErdosStraus (917281+183035160*t) ∧
    ErdosStraus242.IsErdosStraus (11761+1459920*t) ∧
    ErdosStraus242.IsErdosStraus (171968161+316737960*t) := by sorry
