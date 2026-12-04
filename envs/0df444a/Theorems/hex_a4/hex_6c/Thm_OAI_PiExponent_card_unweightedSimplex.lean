-- Prove2me | Theorems.hex_a4.hex_6c.Thm_OAI_PiExponent_card_unweightedSimplex
-- name    : OAI.PiExponent.card_unweightedSimplex
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:55:45.510524+00:00
-- url     : https://prove2.me/theorems/a46ce162-9a79-53b3-bc0e-9323ee6a7fbb
-- title:
--   Exact lattice count for an unweighted simplex
-- statement:
--   For nonnegative integers $d,N$, the number of tuples $(a_1,\ldots,a_d)$ of nonnegative integers with $\sum_i a_i\le N$ is $\binom{N+d}{d}$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Polynomials/SimplexUnweighted.lean#L24-L58

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent

theorem OAI.PiExponent.card_unweightedSimplex (d N : ℕ) :
    (unweightedSimplex d N).card = (N + d).choose d := by sorry
