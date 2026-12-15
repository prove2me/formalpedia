-- Prove2me | Theorems.hex_6e.hex_21.Thm_SymQStab_Nine_exteriorHighSmallW1Tail
-- name    : SymQStab.Nine.exteriorHighSmallW1Tail
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:14:58.046313+00:00
-- url     : https://prove2.me/theorems/6e21bf52-6975-5a5f-b104-4a0290e03ab5
-- title:
--   High-$\rho$ ultra-near-1 tail with $W_1\le 1/2$
-- statement:
--   ## Ultra-near-$1$ exterior tail, small $W_1$
--
--   For balanced monotone Boolean non-dictator $g$ with $W_1(g)\le 1/2$ and $\rho\in[9999/10000,1)$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   This is the analytic Courtade–Kumar tail of YuQ9 Claim 5b, specialized to $W_1\le 1/2$.
-- source:
--   https://arxiv.org/abs/2612.11578; YuQ9.Exterior.Claim5b claim5b_tail

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.exteriorHighSmallW1Tail :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 9999 / 10000 ≤ ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
