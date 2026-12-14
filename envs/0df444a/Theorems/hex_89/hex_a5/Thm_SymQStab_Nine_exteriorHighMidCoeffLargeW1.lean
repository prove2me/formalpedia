-- Prove2me | Theorems.hex_89.hex_a5.Thm_SymQStab_Nine_exteriorHighMidCoeffLargeW1
-- name    : SymQStab.Nine.exteriorHighMidCoeffLargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T09:28:12.31599+00:00
-- url     : https://prove2.me/theorems/89a5eca2-3117-5270-8c38-d3626e5cd4ec
-- title:
--   Exterior high-$\rho$ strict inequality when $W_1(g)>2/3$ and $1/10<\max_i\hat g(i)<9/20$
-- statement:
--   ## Exterior high-$\rho$ band: mid-size top coefficient and $W_1(g)>2/3$
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be balanced, monotone and not a dictator, and let $\rho\in(15/16,1)$. Write $\hat g(i)=\mathbb{E}[g(x)\,x_i]$ and $W_1(g)=\sum_i\hat g(i)^2$. Assume
--
--   $$W_1(g)>\tfrac23,\qquad \hat g(i)<\tfrac9{20}\ \text{for all } i,\qquad \hat g(i_0)>\tfrac1{10}\ \text{for some } i_0 .$$
--
--   Then
--
--   $$\mathbb{E}\bigl[F_9(T_\rho g)\bigr]<F_9(\rho),\qquad F_9(t)=36t^2+126t^4+84t^6+9t^8 .$$
--
--   This is the remaining core of `SymQStab.Nine.exteriorHighLargeW1SmallCoeff`. The other cases are proved there directly: $W_1(g)\le 2/3$ by the Parseval bound $\mathbb{E}[(1-|T_\rho g|)(1+|T_\rho g|-\rho^2)]\ge(1-\rho)(1+\rho-W_1\rho^2)$ (eight $\rho$-bands), and $\max_i\hat g(i)\ge 9/20$ by the section (edge-decomposition) argument along the top coordinate. The lower bound $\max_i \hat g(i)>1/10$ comes from `SymQStab.Nine.levelOneCapSmallCoeff`. Examples in this range include majority on $5$ or $7$ bits ($W_1=45/64$, $\hat g(i)=3/8$, and $W_1=175/256$, $\hat g(i)=5/16$). In the source this region is handled by the Claim 5a section subcover on $[15/16,99/100]$ and by the balanced Courtade–Kumar bound on $[99/100,1)$.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.8, Prop. 4.29 (Claim 5a/5b); sub-case of SymQStab.Nine.exteriorHighLargeW1SmallCoeff

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)

theorem SymQStab.Nine.exteriorHighMidCoeffLargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → (∀ i : Fin N, fc g {i} < 9 / 20) → (∃ i : Fin N, 1 / 10 < fc g {i}) →
      15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by sorry
