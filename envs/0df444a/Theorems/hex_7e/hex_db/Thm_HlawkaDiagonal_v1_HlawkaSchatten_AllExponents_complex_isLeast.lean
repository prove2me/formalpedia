-- Prove2me | Theorems.hex_7e.hex_db.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AllExponents_complex_isLeast
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AllExponents.complex_isLeast
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T00:50:34.085091+00:00
-- url     : https://prove2.me/theorems/7edb84df-88a9-5ccd-b9b2-20c4bce6131b
-- title:
--   Sharp complex coordinate Hlawka constant for every p >= 1
-- statement:
--   For every real exponent p >= 1, cyclicConstant p is the least Hlawka constant for the complex coordinate lp norm, uniformly over all finite dimensions.
-- source:
--   Ezzeri Esa; source commit 63734c54471eec3a212ffcf8e2d0885c9435e093; source path HlawkaSchatten/AllExponents/FromCritical.lean; Git blob 969e66761adf44a59f8faf8093594d27616467fe; source SHA-256 9afdda12198599f3c63b231824761e73fce469b04639df4f5d62a0b5c42bcf2d; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact local Git blobs verified; commit deliberately private until the separately authorized GitHub push. Lean 4.33 port with proof-local helpers; public core definitions and three public theorem inputs reused. Full analytic source inventory and content hashes are bound by the upload manifest.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaDiagonal_v1.HlawkaSchatten.AllExponents.complex_isLeast :
    ∀ p : ℝ, 1 ≤ p → IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by sorry
