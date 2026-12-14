-- Prove2me | Theorems.hex_4c.hex_f1.Thm_SymQStab_Nine_slab10LargeW1
-- name    : SymQStab.Nine.slab10LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:10.839329+00:00
-- url     : https://prove2.me/theorems/4cf1c69a-5a28-5e53-a163-42164a5377bd
-- title:
--   Slab 10 (139 / 250, 141 / 250) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $10$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[139 / 250,141 / 250]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab10` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab10LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 139 / 250 ≤ ρ → ρ ≤ 141 / 250 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
