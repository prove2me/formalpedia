-- Prove2me | Theorems.hex_5e.hex_be.Thm_AirrW2CliffordJump_unbounded_clifford_jump_k3_m2
-- name    : AirrW2CliffordJump.unbounded_clifford_jump_k3_m2
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:43:40.881714+00:00
-- url     : https://prove2.me/theorems/5ebe053e-f74d-59c5-b2a6-014b123a972b
-- title:
--   Unbounded Controlled-Gate Jump at $k = 3, m = 2$
-- statement:
--   For every $M \in \mathbb{N}$, construct $n \ge 1$ and $U \in \mathcal{C}_3(n)$ with $U^4 \in \mathcal{P}_n$ such that $CU \in \mathcal{C}_\infty(n+1) \setminus \mathcal{C}_M(n+1)$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-4Z1A3S8MS68DYT0X`](https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4Z1A3S8MS68DYT0X, https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_9c.Def_AirrW2CliffordJump

open Matrix
open AirrW2CliffordJump

theorem AirrW2CliffordJump.unbounded_clifford_jump_k3_m2 (M : ℕ) :
    ∃ (n : ℕ) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      1 ≤ n ∧ InClifford n 3 U ∧ IsPauli n (U ^ 4) ∧
      (∃ K : ℕ, InClifford (n + 1) K (ctrlGate U)) ∧
      ¬ InClifford (n + 1) M (ctrlGate U) := by sorry
