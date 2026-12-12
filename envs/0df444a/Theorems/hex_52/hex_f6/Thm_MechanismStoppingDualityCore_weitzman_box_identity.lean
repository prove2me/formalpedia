-- Prove2me | Theorems.hex_52.hex_f6.Thm_MechanismStoppingDualityCore_weitzman_box_identity
-- name    : MechanismStoppingDualityCore.weitzman_box_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:03:23.151567+00:00
-- url     : https://prove2.me/theorems/52f68e18-8fa1-57ca-8abe-5618d701403e
-- title:
--   Weitzman box identity: **Lemma 6.1 (Pointwise Amortized Decomposition `V_i = κ_i + (V_i - σ_i)_+`).**
-- statement:
--   **Lemma 6.1 (Pointwise Amortized Decomposition `V_i = κ_i + (V_i - σ_i)_+`).**
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MechanismStoppingDualityCore.weitzman_box_identity` from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L2016-L2032

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.weitzman_box_identity (v σ : RatQ) :
    qEq v (qAdd (kappa v σ) (qPosPart (qSub v σ))) := by sorry
