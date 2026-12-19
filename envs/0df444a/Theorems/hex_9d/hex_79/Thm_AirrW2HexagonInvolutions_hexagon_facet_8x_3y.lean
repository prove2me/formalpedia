-- Prove2me | Theorems.hex_9d.hex_79.Thm_AirrW2HexagonInvolutions_hexagon_facet_8x_3y
-- name    : AirrW2HexagonInvolutions.hexagon_facet_8x_3y
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:30:03.832984+00:00
-- url     : https://prove2.me/theorems/9d793593-b5b6-5b27-bf8c-925d1d9b9ece
-- title:
--   Full-4 Hexagon Facet $|8 M_2(T) - 3 M_3(T)| \le 17/3$
-- statement:
--   For every $N \ge 1$ and four $N\times N$ Hermitian unitary involutions, $|8 M_2(T) - 3 M_3(T)| \le 17/3$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-7TJMMEVSNE8VC8N2`](https://airr.science/papers/ARR-2026-7TJMMEVSNE8VC8N2/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-7TJMMEVSNE8VC8N2, https://airr.science/papers/ARR-2026-7TJMMEVSNE8VC8N2/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_42.hex_0c.Def_AirrW2HexagonInvolutions

open Matrix
open AirrW2HexagonInvolutions

theorem AirrW2HexagonInvolutions.hexagon_facet_8x_3y (N : ℕ) (hN : 1 ≤ N) (Q : InvolutionQuad N) :
    |8 * momentM2 Q - 3 * momentM3 Q| ≤ 17 / 3 := by sorry
