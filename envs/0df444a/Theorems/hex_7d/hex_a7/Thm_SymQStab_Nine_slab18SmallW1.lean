-- Prove2me | Theorems.hex_7d.hex_a7.Thm_SymQStab_Nine_slab18SmallW1
-- name    : SymQStab.Nine.slab18SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:14.992757+00:00
-- url     : https://prove2.me/theorems/7da74ee5-323a-5bf1-9f6a-b3e1a7e63a5b
-- title:
--   Slab 18 (31 / 50, 629 / 1000) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $18$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[31 / 50,629 / 1000]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab18` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab18SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 31 / 50 ≤ ρ → ρ ≤ 629 / 1000 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
