-- Prove2me | Theorems.hex_c5.hex_8e.Thm_ConjectureCSharpExt_universal_order_le_24_covering_obstruction
-- name    : ConjectureCSharpExt.universal_order_le_24_covering_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:27:30.398372+00:00
-- url     : https://prove2.me/theorems/c58e878e-f56f-52d4-9623-2cac60d183db
-- title:
--   Universal order le 24 covering obstruction: Universal order `|A| <= 24` normal-covering exclusion arithmetic core (ALL finite groups `A`,
-- statement:
--   Universal order `|A| <= 24` normal-covering exclusion arithmetic core (ALL finite groups `A`,
--       abelian AND non-abelian):
--       1. If prime `p >= 5` divides `|K_j|` and `|Q_j| = |A| / |K_j| >= 5`, then `|A| >= 25`!
--       2. On `|A| ∈ {18, 24}`, quotients `q ∈ {9, 12}` force `|K| = 2`, and `2 % 3 = 2 ≠ 0`,
--          so no element of order `3` can lie in `K`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConjectureCSharpExt.universal_order_le_24_covering_obstruction` from `lean/ConjectureCSharpExt.lean` (`ARR-2026-13ZRYKP1RX94DRKF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Counterexamples to Conjecture C: 2,166,998x Minimal-Order Reduction via 2^{1+4}_-, All-Finite-Group Quotient Minimality (|A| >= 25, k >= 6), Fitting-Heigh", AIRR.SCIENCE record ARR-2026-13ZRYKP1RX94DRKF, https://airr.science/papers/ARR-2026-13ZRYKP1RX94DRKF/ (DOI: 10.5281/zenodo.24731854) — lean/ConjectureCSharpExt.lean#L184-L203

import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt

theorem ConjectureCSharpExt.universal_order_le_24_covering_obstruction :
    (∀ a k q p : Nat, 5 ≤ p → p ≤ k → 5 ≤ q → a = k * q → 25 ≤ a) ∧
    (∀ a k q : Nat, a ≤ 24 → 2 ≤ k → 5 ≤ q → a = k * q →
      (a = 18 → q = 9 → k = 2) ∧
      (a = 24 → q = 12 → k = 2)) ∧
    (2 % 3 = 2) := by sorry
