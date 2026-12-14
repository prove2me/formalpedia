-- Prove2me | Theorems.hex_4a.hex_c8.Thm_SymQStab_Nine_exteriorHighLargeW1
-- name    : SymQStab.Nine.exteriorHighLargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:06:10.096904+00:00
-- url     : https://prove2.me/theorems/4ac88ee0-b689-5702-88c9-f26c2025749b
-- title:
--   Exterior high-$\rho$ strict inequality when $W_1(g)>1/2$
-- statement:
--   ## Exterior high-$\rho$ band, large level-one weight
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be balanced, monotone, and non-dictator, and let $\rho\in(15/16,1)$.
--   If $W_1(g)>1/2$, then
--
--   $$\mathbb{E}\bigl[F_9(T_\rho g)\bigr] < F_9(\rho).$$
--
--   This is the large-$W_1$ half of the exterior high-correlation claim (manuscript §4.8 / YuQ9 Claims 3 and 5a for large level-one mass).
-- source:
--   https://arxiv.org/abs/2612.11578 §4.8; https://github.com/google-research/symmetric-q-stability-lean YuQ9.Exterior

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.exteriorHighLargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
