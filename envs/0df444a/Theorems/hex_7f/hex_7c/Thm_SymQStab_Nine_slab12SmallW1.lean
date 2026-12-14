-- Prove2me | Theorems.hex_7f.hex_7c.Thm_SymQStab_Nine_slab12SmallW1
-- name    : SymQStab.Nine.slab12SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:13.119767+00:00
-- url     : https://prove2.me/theorems/7f7ce015-28e6-5115-b502-8ce42bbb062f
-- title:
--   Slab 12 (143 / 250, 29 / 50) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $12$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[143 / 250,29 / 50]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab12` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab12SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 143 / 250 ≤ ρ → ρ ≤ 29 / 50 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
