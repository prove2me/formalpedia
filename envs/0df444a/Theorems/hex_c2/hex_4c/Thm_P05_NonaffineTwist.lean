-- Prove2me | Theorems.hex_c2.hex_4c.Thm_P05_NonaffineTwist
-- name    : P05_NonaffineTwist
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:37:40.719548+00:00
-- url     : https://prove2.me/theorems/c24c74c3-d267-57ae-ad64-72e968124aec
-- title:
--   Swapping 0 and 1 commutes with XOR by 1 but violates the affine XOR identity
-- statement:
--   On the eight three-bit words, let t exchange 0 and 1 and fix every other word. Then t is an involution, is injective and surjective, and satisfies t(x XOR 1) = t(x) XOR 1 for every x. Yet t(6) differs from t(0) XOR t(2) XOR t(4). Since 6 = 2 XOR 4, t does not satisfy AffineXor.
-- source:
--   Historical P13 workbench A/P05-nonaffine-twist-20261208T134300Z/Proof.lean (SHA-256 7318b36eb8d2cbc9b9ca6222598b96f0a581e4c66711bbd580edf04b464fa4f2), P05.involution, pairs, rectangle_failure and excludes_affine_xor. README.md cites research-archive/math-seats/live/2026-12-08/P05-20261208T133900Z.jsonl at e92f16bcaf3e0346798e114e30b14c72fbb9b62c. Injectivity and surjectivity are derived here from involution.

import Definitions.hex_ee.hex_4f.Def_P05_NonaffineTwistModel

theorem P05_NonaffineTwist : P05.Statement := by sorry
