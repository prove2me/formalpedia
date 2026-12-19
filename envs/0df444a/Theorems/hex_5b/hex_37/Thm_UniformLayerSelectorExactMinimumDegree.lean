-- Prove2me | Theorems.hex_5b.hex_37.Thm_UniformLayerSelectorExactMinimumDegree
-- name    : UniformLayerSelectorExactMinimumDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-19T00:20:23.91236+00:00
-- url     : https://prove2.me/theorems/5b371c0f-35a2-521c-b660-ba6cd1afbb76
-- title:
--   Exact minimum degree for a uniform Hamming layer
-- statement:
--   For all natural numbers n and h with 1 ≤ h ≤ n, there exists a zero-constant polynomial over ZMod 2 on Fin n whose Boolean evaluation is 1 on every support of size h and whose ordinary total degree is exactly min(2^(Nat.factorization h 2), n-h+1). Every zero-constant polynomial with those layer values has total degree at least this minimum, without assuming symmetry or multilinearity.
-- source:
--   UniformLayerSelector source package and P06-12:20261218T115851Z:01.

import Definitions.hex_7c.hex_75.Def_UniformLayerSelector

theorem UniformLayerSelectorExactMinimumDegree : UniformLayerSelector.Statement := by sorry
