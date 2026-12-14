-- Prove2me | Theorems.hex_7f.hex_95.Thm_SymQStab_Nine_exteriorHighSmallW1
-- name    : SymQStab.Nine.exteriorHighSmallW1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:06:09.946708+00:00
-- url     : https://prove2.me/theorems/7f95d3e1-4e8a-5e81-b1ae-69614e848ac3
-- title:
--   Exterior high-$\rho$ strict inequality when $W_1(g)\le 1/2$
-- statement:
--   ## Exterior high-$\rho$ band, small level-one weight
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be balanced, monotone, and non-dictator, and let $\rho\in(15/16,1)$.
--   If the level-one Fourier weight satisfies $W_1(g)\le 1/2$, then
--
--   $$\mathbb{E}\bigl[F_9(T_\rho g)\bigr] < F_9(\rho).$$
--
--   This is the small-$W_1$ half of the exterior high-correlation claim (manuscript §4.8 / YuQ9 Claim 4 high-scalar + Claim 5b for $W_1\le 1/2$).
-- source:
--   https://arxiv.org/abs/2612.11578 §4.8; https://github.com/google-research/symmetric-q-stability-lean YuQ9.Exterior

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.exteriorHighSmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
