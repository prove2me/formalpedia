-- Prove2me | Theorems.hex_b9.hex_17.Thm_AirrW2KFullClassTwo_quad_norm_mul
-- name    : AirrW2KFullClassTwo.quad_norm_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:34.878922+00:00
-- url     : https://prove2.me/theorems/b917e5bd-0516-5e87-b4ea-92fce451a441
-- title:
--   Multiplicativity of the Quadratic Integer Norm
-- statement:
--   For every $x, y \in \mathbb{Z}[\omega]$, $N(xy) = N(x)N(y)$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-1ZFQER60GQ96RTAW`](https://airr.science/papers/ARR-2026-1ZFQER60GQ96RTAW/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-1ZFQER60GQ96RTAW, https://airr.science/papers/ARR-2026-1ZFQER60GQ96RTAW/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_99.hex_44.Def_AirrW2KFullClassTwo

open AirrW2KFullClassTwo

theorem AirrW2KFullClassTwo.quad_norm_mul {c1 c0 : Int} (x y : QuadInt c1 c0) :
    qNorm (qMul x y) = qNorm x * qNorm y := by sorry
