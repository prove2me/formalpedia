-- Prove2me | Theorems.hex_73.hex_67.Thm_brocard_endpoint
-- name    : brocard_endpoint
-- status  : Proved
-- author  : @Tariolle
-- created : 2026-12-17T00:56:19.102599+00:00
-- url     : https://prove2.me/theorems/73679fbf-4a15-5636-8563-b76b0abdd2a0
-- title:
--   Numerical endpoint of the Brocard reduction for $n\ge10^6$
-- statement:
--   Let $n\ge10^6$ and $X\ge1$ be natural numbers with $n!=4X(X+1)$. Then
--
--   $$2\Bigl(\max\bigl(\tfrac{\log(X+1)}3,10\bigr)+2.333\Bigr)+0.928\log\bigl(n\#\bigr)+0.536\log\Bigl(\tbinom{n}{\lfloor n/2\rfloor}(n+1)\Bigr)+1.392\log3<0.464\bigl(\log X+\log(X+1)\bigr),$$
--
--   where $n\#$ is the primorial (product of the primes $\le n$).
--
--   This is the purely numerical step of the Brocard reduction: the left side is the upper bound produced by the cyclic height inequality for the primitive sum $(X,X+1,1)$, and the inequality shows that this bound is violated once $n\ge10^6$, because $\log n!$ grows like $n\log n$ while the primorial and the central binomial coefficient only grow like $n$.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Section 3 (proof of Lemma 4). Lean: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/BrocardEndpoint.lean#L61-L92

import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

theorem brocard_endpoint {n X : ℕ} (hn : 1000000 ≤ n) (hx : 0 < X)
    (hf : n.factorial = 4 * (X * (X+1))) :
    2 * (max (log ((X+1:ℕ):ℝ) / 3) 10 + 2.333) + 0.928 * log (primorial n) +
      0.536 * log ((n.choose (n/2) * (n+1):ℕ):ℝ) + 1.392 * log 3 <
    0.464 * (log X + log ((X+1:ℕ):ℝ)) := by sorry
