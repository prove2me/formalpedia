-- Prove2me | Theorems.hex_7a.hex_95.Thm_AirrW2HexagonInvolutions_su3_spectral_deltoid_matrix
-- name    : AirrW2HexagonInvolutions.su3_spectral_deltoid_matrix
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:29:42.033074+00:00
-- url     : https://prove2.me/theorems/7a95c3b3-fe00-5f6c-b446-f3eae6fba3c1
-- title:
--   Matrix-Level $\mathrm{SU}(3)$ Spectral-Deltoid Inequality
-- statement:
--   For every $H \in \mathrm{SU}(3)$, $4 + 9 \cdot \frac{1}{3}\mathrm{Re}\,\mathrm{Tr}(H) - \frac{1}{3}\mathrm{Re}\,\mathrm{Tr}(H^2) \ge 0$.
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

theorem AirrW2HexagonInvolutions.su3_spectral_deltoid_matrix (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : IsSU3 H) :
    0 ≤ 4 + 9 * normReTr H - normReTr (H * H) := by sorry
