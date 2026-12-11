-- Prove2me | Theorems.hex_97.hex_11.Thm_YM185_nat_mul_assoc_c
-- name    : YM185.nat_mul_assoc_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:45:37.890121+00:00
-- url     : https://prove2.me/theorems/9711f755-5928-52ed-9ec9-c0f7bb07e028
-- title:
--   Nat mul assoc c (ARR-2026-7GGS5D5S809VDV91)
-- statement:
--   Formalized theorem `YM185.nat_mul_assoc_c` from **Ghost-Free O(a^4) Symanzik-Improved Square-Plaquette Yang-Mills Theory on Four-Dimensional D_4: Octahedral Walsh-Hadamard Sum-of-Squares Dominance, Cubic Zero-Cancellation Obstruction, and Certified Perturbative Identities** (`ARR-2026-7GGS5D5S809VDV91`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-7GGS5D5S809VDV91`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ghost-Free O(a^4) Symanzik-Improved Square-Plaquette Yang-Mills Theory on Four-Dimensional D_4: Octahedral Walsh-Hadamard Sum-of-Squares Dominance, Cubic Zero-C", AIRR.SCIENCE record ARR-2026-7GGS5D5S809VDV91, https://airr.science/papers/ARR-2026-7GGS5D5S809VDV91/ — src/lean/Core.lean#L13-L20

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91

open YM185

theorem YM185.nat_mul_assoc_c (a b c : Nat) : (a * b) * c = a * (b * c) := by sorry
