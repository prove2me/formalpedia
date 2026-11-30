-- Prove2me | Theorems.hex_9a.hex_45.Thm_RamanujanLiftTower136_Tower_trace_small
-- name    : RamanujanLiftTower136.Tower.trace_small
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:19:14.12912+00:00
-- url     : https://prove2.me/theorems/9a451bc7-6d7b-52d8-aae5-5a9899c8636b
-- title:
--   Integers of $\mathbb{Q}(\sqrt{17})$ with both embeddings in $(-2,2)$
-- statement:
--   Let $t=(a+b\sqrt{17})/2\in\mathcal O_F$, $F=\mathbb{Q}(\sqrt{17})$, with $a,b\in\mathbb{Z}$ of the same parity. If both real embeddings satisfy
--
--   $$
--   \left|\frac{a+b\sqrt{17}}{2}\right|<2,\qquad \left|\frac{a-b\sqrt{17}}{2}\right|<2,
--   $$
--
--   then $b=0$ and $t=a/2\in\{-1,0,1\}$.
--
--   In the proof of Proposition 3.3 this is applied to the reduced trace $t=\operatorname{trd}(x)$ of a noncentral norm-one unit $x$ of a definite quaternion order. At each real place such a quaternion has trace in $(-2,2)$. The difference of the two embeddings is $b\sqrt{17}$, so $|b|\sqrt{17}<4$ and $b=0$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3, proof of Proposition 3.3 (Arithmetic base data), following [KV26a, Lemma 7.1]: 'Write t = trd(x) = (a+br)/2 ... |b|r < 4 and therefore b = 0. Hence t ∈ Z and t ∈ {−1,0,1}.'

import Mathlib

theorem RamanujanLiftTower136.Tower.trace_small (a b : ℤ) (hpar : a ≡ b [ZMOD 2])
    (h1 : |((a : ℝ) + b * Real.sqrt 17) / 2| < 2)
    (h2 : |((a : ℝ) - b * Real.sqrt 17) / 2| < 2) :
    b = 0 ∧ (a = -2 ∨ a = 0 ∨ a = 2) := by sorry
