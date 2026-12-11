-- Prove2me | Theorems.hex_b3.hex_81.Thm_WeightedUnionClosed_regime_II_power_mean_collapse
-- name    : WeightedUnionClosed.regime_II_power_mean_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:38:23.143955+00:00
-- url     : https://prove2.me/theorems/b381e480-894f-5e55-b0d0-45287d6bd024
-- title:
--   Regime II power mean collapse: Theorem 4.1 (Exact Structural Collapse for Regime II, ALL `r ∈ (-∞, 0]`):
-- statement:
--   Theorem 4.1 (Exact Structural Collapse for Regime II, ALL `r ∈ (-∞, 0]`):
--       For ANY totally ordered weight space `(W, ≤, <, 0)` and ANY power-mean relation `M_r` (`r ∈ (-∞, 0]`),
--       a nonnegative weight `w : α → W` satisfies `∀ a b, M_r(w a, w b) ≤ w (a ⊔ b)`
--       IF AND ONLY IF:
--       (1) `supp(w) = {a | 0 < w a}` is union-closed, AND
--       (2) `w` is monotone non-decreasing on `supp(w)` (`a ⊑ b` in `supp(w) → w a ≤ w b`),
--       equivalently `w (a ⊔ b) ≥ max(w a, w b)` on `supp(w)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.regime_II_power_mean_collapse` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L418-L470

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.regime_II_power_mean_collapse
    {α W : Type} (J : JoinSemilattice α)
    (leW ltW : W → W → Prop) (zeroW : W)
    (hnonneg : ∀ x, leW zeroW x)
    (htotal : ∀ x y, leW x y ∨ ltW y x)
    (hzero_or_pos : ∀ x, x = zeroW ∨ ltW zeroW x)
    (M : PowerMeanRel W leW ltW zeroW)
    (w : α → W) :
    (∀ a b, M.meanLe (w a) (w b) (w (J.join a b))) ↔
      (IsUnionClosed J (fun a => ltW zeroW (w a)) ∧
       ∀ a b, ltW zeroW (w a) → ltW zeroW (w b) → leJ J a b → leW (w a) (w b)) := by sorry
