-- Prove2me | Theorems.hex_b2.hex_7c.Thm_WeightedUnionClosed_bernoulli_decay_nat
-- name    : WeightedUnionClosed.bernoulli_decay_nat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:37:59.768921+00:00
-- url     : https://prove2.me/theorems/b27cf25c-617d-5515-b871-5edf5455fa1f
-- title:
--   Bernoulli decay nat: Bernoulli's inequality in exact cleared natural-number form:
-- statement:
--   Bernoulli's inequality in exact cleared natural-number form:
--       `(G + 1)^M ≥ G^M + M * G^(M - 1)`, ensuring `(G / (G + 1))^M ≤ G / (G + M)` constructively!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.bernoulli_decay_nat` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L338-L358

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.bernoulli_decay_nat (G M : Nat) :
    (G + M) * G ^ M ≤ G * (G + 1) ^ M := by sorry
