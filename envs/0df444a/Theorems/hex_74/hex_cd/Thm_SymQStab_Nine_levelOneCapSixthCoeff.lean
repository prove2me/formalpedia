-- Prove2me | Theorems.hex_74.hex_cd.Thm_SymQStab_Nine_levelOneCapSixthCoeff
-- name    : SymQStab.Nine.levelOneCapSixthCoeff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T13:14:12.617873+00:00
-- url     : https://prove2.me/theorems/74cdb099-c76b-53ce-8c83-64098370d5ab
-- title:
--   Level-one cap: $|\hat g(i)|\le 1/6$ for all $i$ implies $W_1(g)\le 2/3$
-- statement:
--   ## Level-one cap for Boolean functions with level-one coefficients at most $1/6$
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ and write $\hat g(i)=\mathbb{E}[g(x)x_i]$. If $|\hat g(i)|\le 1/6$ for every $i$, then
--
--   $$W_1(g)=\sum_i\hat g(i)^2\le\tfrac23.$$
--
--   **Role and proof idea.** This is the same type of statement as the proved `SymQStab.Nine.levelOneCapSmallCoeff` (cap $1/10$) and `SymQStab.Nine.levelOneCapMidCoeff` (cap $9/20$, bound $17/20$). Put $s=\sqrt{W_1}$ and $u_i=\hat g(i)/s$. Then $s=\mathbb{E}[g\sum_iu_ix_i]\le\mathbb{E}|\sum_iu_ix_i|$. If $W_1>2/3$ then $s>0.8164$ and $|u_i|\le 41/200$, and the Peano–Stein–Fejér Khintchine bound $\mathbb{E}|\sum u_ix_i|\le\sqrt{2/\pi}\,(1+\delta^2/(2\sqrt{1-\delta^2}))$ gives $s<0.8152$, a contradiction. In the sketch of `exteriorHighMidCoeffLowBandSmallTop` this lemma excludes the case $\max_i\hat g(i)\le 1/6$.
-- source:
--   arXiv:2612.11578 (Symmetric q-stability of Boolean functions on [1/2,9]), Lemma 3.2(1) (Peano–Stein–Fejér Khintchine bound) applied as in Lemma 4.31 (level-one caps).

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (IsBoolean)
open SymQStab.Structure (fc W1)

theorem SymQStab.Nine.levelOneCapSixthCoeff :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ),
      IsBoolean g → (∀ i : Fin N, |fc g {i}| ≤ 1 / 6) → W1 g ≤ 2 / 3 := by sorry
