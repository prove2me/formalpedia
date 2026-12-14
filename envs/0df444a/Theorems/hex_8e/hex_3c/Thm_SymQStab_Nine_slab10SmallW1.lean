-- Prove2me | Theorems.hex_8e.hex_3c.Thm_SymQStab_Nine_slab10SmallW1
-- name    : SymQStab.Nine.slab10SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:18.990563+00:00
-- url     : https://prove2.me/theorems/8e3c53d7-be43-5aa9-8205-e06c8d5a190c
-- title:
--   Slab 10 (139 / 250, 141 / 250) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $10$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[139 / 250,141 / 250]$ with $W_1(g)\le 1/2$,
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

theorem SymQStab.Nine.slab10SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 139 / 250 ≤ ρ → ρ ≤ 141 / 250 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
