-- Prove2me | Theorems.hex_a4.hex_36.Thm_D4TrialityDuality_two_mul_le_sq_add_sq
-- name    : D4TrialityDuality.two_mul_le_sq_add_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:11:27.948177+00:00
-- url     : https://prove2.me/theorems/a43601fc-a2dd-5399-8e7a-8785138d5f6b
-- title:
--   Two mul le sq add sq (ARR-2026-4QXBFER5338X7V5N)
-- statement:
--   Formalized theorem `D4TrialityDuality.two_mul_le_sq_add_sq` from **The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills** (`ARR-2026-4QXBFER5338X7V5N`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` (`ARR-2026-4QXBFER5338X7V5N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean#L317-L342

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem D4TrialityDuality.two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by sorry
