-- Prove2me | Theorems.hex_cd.hex_e7.Thm_Euler1737_exp_one_irrational
-- name    : Euler1737.exp_one_irrational
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:03:46.738393+00:00
-- url     : https://prove2.me/theorems/cde7825a-8454-5e95-865e-12cf4efe32f1
-- title:
--   e is irrational (Euler 1737)
-- statement:
--   Let $e=\exp(1)=\sum_{k\ge 0}\frac{1}{k!}$ be Euler's number. Then $e$ is irrational:
--
--   $$
--   e\notin\mathbb{Q}.
--   $$
--
--   Euler obtained this in 1737 from the infinite continued fraction expansion of $e$ (a rational number has a finite continued fraction). It is the first irrationality result for $e$ and the prototype of later irrationality and transcendence proofs (Lambert for $\pi$, Hermite for the transcendence of $e$).
--
--   **Formalization Note** `Irrational x` in Mathlib means that $x$ is not in the range of the cast $\mathbb{Q}\to\mathbb{R}$.
-- source:
--   L. Euler, De fractionibus continuis dissertatio (E71), Commentarii academiae scientiarum Petropolitanae 9 (1744; written 1737), pp. 98-137, https://scholarlycommons.pacific.edu/euler-works/71/ (continued fraction of e; irrationality follows since rationals have finite continued fractions)

import Mathlib

namespace Euler1737
theorem exp_one_irrational : Irrational (Real.exp 1) := by sorry
end Euler1737
