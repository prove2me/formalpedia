-- Prove2me | Theorems.hex_89.hex_e0.Thm_GaspariniIacopetta2026_lemma_1_tight
-- name    : GaspariniIacopetta2026.lemma_1_tight
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:32.298727+00:00
-- url     : https://prove2.me/theorems/89e03f8e-cc20-5e0b-941b-c6caada586ba
-- title:
--   Lemma 1 is attained by (q, 0, 1-q) versus (q-delta, delta, 1-q)
-- statement:
--   For 0 < delta <= q <= 1 the distributions (q, 0, 1-q) and (q-delta, delta, 1-q), with the first two outcomes accepted, are at distance delta, both succeed with probability q, and their conditional distributions are exactly min(1, delta/max(q, q~)) = delta/q apart.
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Lemma 1, proof

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem lemma_1_tight (q δ : ℝ) (hδ : 0 < δ) (hδq : δ ≤ q) (hq1 : q ≤ 1) :
    let P : Option (Fin 2) → ℝ := fun o => Option.elim o (1 - q) ![q, 0]
    let Q : Option (Fin 2) → ℝ := fun o => Option.elim o (1 - q) ![q - δ, δ]
    IsDist P ∧ IsDist Q ∧ tv P Q = δ ∧ succ P = q ∧ succ Q = q ∧
      tv (condSucc P) (condSucc Q) = min 1 (tv P Q / max (succ P) (succ Q)) := by
  sorry

end GaspariniIacopetta2026
