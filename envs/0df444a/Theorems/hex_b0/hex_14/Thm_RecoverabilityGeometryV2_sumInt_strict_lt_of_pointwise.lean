-- Prove2me | Theorems.hex_b0.hex_14.Thm_RecoverabilityGeometryV2_sumInt_strict_lt_of_pointwise
-- name    : RecoverabilityGeometryV2.sumInt_strict_lt_of_pointwise
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:46:06.397495+00:00
-- url     : https://prove2.me/theorems/b014e724-c0ba-5c06-adca-3070c4d28a8a
-- title:
--   Sum Int strict lt of pointwise (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.sumInt_strict_lt_of_pointwise` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L287-L309

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.sumInt_strict_lt_of_pointwise :
    ∀ (xs ys : List Int) (hlen : xs.length = ys.length), xs ≠ [] ->
      (∀ i (h : i < xs.length), xs[i] < ys[i]'(hlen ▸ h)) ->
      sumInt xs < sumInt ys := by sorry
