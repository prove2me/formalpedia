-- Prove2me | Theorems.hex_9e.hex_66.Thm_SymQStab_Nine_slab00SmallW1Upper
-- name    : SymQStab.Nine.slab00SmallW1Upper
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T13:38:30.21952+00:00
-- url     : https://prove2.me/theorems/9e66eed5-9476-5f77-ab24-38ad2c7e5d98
-- title:
--   Slab 00, upper sub-slab $[3/16, 1/4]$ with $7/20 < W_1(g) \le 1/2$
-- statement:
--   ## Slab 00, upper sub-slab, level-one weight in $(7/20, 1/2]$
--
--   Let $N \ge 0$ and let $g : \{-1,1\}^N \to \{-1,1\}$ be a balanced, monotone Boolean function that is not a dictator or anti-dictator $\pm x_i$. Write $T_\rho$ for the Bonami--Beckner noise operator, $\hat g(\{i\}) = \mathbb{E}[g(x)\,x_i]$ for the level-one Fourier coefficients, $W_1(g) = \sum_i \hat g(\{i\})^2$ for the level-one Fourier weight, and $F_9(t) = 36t^2 + 126t^4 + 84t^6 + 9t^8 = 256\,S_9(t) - 1$ for the shifted symmetric $q = 9$ potential.
--
--   If $7/20 < W_1(g) \le 1/2$, then for every $\rho \in [3/16, 1/4]$,
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[F_9(T_\rho g(x))\bigr] < F_9(\rho).
--   $$
--
--   This is the part of `SymQStab.Nine.slab00SmallW1` (slab $00 = [3/20, 1/4]$ of the Section 4.11 interior cover, restricted to $W_1(g) \le 1/2$) that is not covered by the moment estimates based on Parseval, the identity $\mathbb{E}[g\,T_\rho g] = \sum_S \rho^{|S|}\hat g(S)^2$ and $(2\to4)$ hypercontractivity: those estimates cover $\rho \in [3/20, 3/16]$ for all $W_1(g) \le 1/2$, and $\rho \in [3/16, 1/4]$ for $W_1(g) \le 7/20$. Together with them, this statement reduces `SymQStab.Nine.slab00SmallW1`.
-- source:
--   A. Javanmard, V. Mirrokni, D. P. Woodruff, A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9], arXiv:2612.11578, Section 4.11 (interior slab 00 = [3/20, 1/4]), level-one weight band 7/20 < W_1 <= 1/2, sub-slab [3/16, 1/4]

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab00SmallW1Upper :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      7 / 20 < W1 g → W1 g ≤ 1 / 2 → 3 / 16 ≤ ρ → ρ ≤ 1 / 4 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
