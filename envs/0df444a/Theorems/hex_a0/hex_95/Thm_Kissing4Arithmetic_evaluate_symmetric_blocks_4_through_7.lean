-- Prove2me | Theorems.hex_a0.hex_95.Thm_Kissing4Arithmetic_evaluate_symmetric_blocks_4_through_7
-- name    : Kissing4Arithmetic.evaluate_symmetric_blocks_4_through_7
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T22:06:46.589862+00:00
-- url     : https://prove2.me/theorems/a095c9f4-6a99-5b6e-a47d-cee1d866e717
-- title:
--   Exact evaluation of four-dimensional symmetric kernel blocks 4–7
-- statement:
--   For degrees 4 through 7, evaluating each sparse integer table on three real inner products gives 12884901888 times its symmetric rational three-point kernel block.
-- source:
--   Exact expansion of the F blocks and margin in Zarco’s degree-14 four-dimensional rational certificate (https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json), with the symmetric three-point normalization of Bachoc and Vallentin (https://arxiv.org/abs/math/0608426).

import Definitions.hex_96.hex_5a.Def_KissingNumberFourSymmetricTerms

theorem Kissing4Arithmetic.evaluate_symmetric_blocks_4_through_7 (u v t : ℝ) :
    (Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms4 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 4) u v t)
    ∧ (Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms5 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 5) u v t)
    ∧ (Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms6 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 6) u v t)
    ∧ (Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms7 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 7) u v t) := by sorry
