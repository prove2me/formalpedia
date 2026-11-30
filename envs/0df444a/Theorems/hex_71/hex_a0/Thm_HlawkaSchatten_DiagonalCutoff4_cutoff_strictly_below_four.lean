-- Prove2me | Theorems.hex_71.hex_a0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_strictly_below_four
-- name    : HlawkaSchatten.DiagonalCutoff4.cutoff_strictly_below_four
-- status  : Proved
-- author  : @DavidDenisov
-- created : 2026-11-27T22:40:05.777198+00:00
-- url     : https://prove2.me/theorems/71a084b7-142f-58c7-8929-fdd110b93bb1
-- title:
--   The sharp diagonal Hlawka formula persists below four
-- statement:
--   For a finite complex coordinate space with its $p$-norm, the sharp Hlawka constant is the least coefficient $C$ for which the triple triangle deficit is bounded by $C$ times the sum of the three pair deficits. The statement asserts that there is a real $q$ with $2<q<4$ such that, for every $p\ge q$, the least dimension-independent $C$ equals the cyclic variational formula $K_p$. The theorem extends the range of the formula beyond the previous cutoff at 4. The interval from 2 up to the new cutoff remains the subject of the [existing mission](https://prove2.me/missions/8bd305ac-af51-4e25-b5da-91b56a28b99a).
-- source:
--   Original continuation argument for https://prove2.me/missions/8bd305ac-af51-4e25-b5da-91b56a28b99a. Previous cutoff: https://prove2.me/theorems/0ee0074e-f0be-4d07-89a9-f8012acf0199. Context: Seokbin Lee, arXiv:2611.30356v1, Section 3, Question 3.2.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff4.cutoff_strictly_below_four :
    ∃ q : ℝ, 2 < q ∧ q < 4 ∧ ∀ p : ℝ, q ≤ p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
        (cyclicConstant p) := by sorry
