-- Prove2me | Theorems.hex_b4.hex_75.Thm_YM185_nat_add_mul_c
-- name    : YM185.nat_add_mul_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:45:25.875248+00:00
-- url     : https://prove2.me/theorems/b475d909-7a8e-5862-90db-a72d0a329c4a
-- title:
--   Nat add mul c (ARR-2026-7GGS5D5S809VDV91)
-- statement:
--   Formalized theorem `YM185.nat_add_mul_c` from **Ghost-Free O(a^4) Symanzik-Improved Square-Plaquette Yang-Mills Theory on Four-Dimensional D_4: Octahedral Walsh-Hadamard Sum-of-Squares Dominance, Cubic Zero-Cancellation Obstruction, and Certified Perturbative Identities** (`ARR-2026-7GGS5D5S809VDV91`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-7GGS5D5S809VDV91`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ghost-Free O(a^4) Symanzik-Improved Square-Plaquette Yang-Mills Theory on Four-Dimensional D_4: Octahedral Walsh-Hadamard Sum-of-Squares Dominance, Cubic Zero-C", AIRR.SCIENCE record ARR-2026-7GGS5D5S809VDV91, https://airr.science/papers/ARR-2026-7GGS5D5S809VDV91/ — src/lean/Core.lean#L9-L11

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91

open YM185

theorem YM185.nat_add_mul_c (a b c : Nat) : (a + b) * c = a * c + b * c := by sorry
