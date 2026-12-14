-- Prove2me | Theorems.hex_5c.hex_6a.Thm_SymQStab_Nine_slab02SmallW1
-- name    : SymQStab.Nine.slab02SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:51.954295+00:00
-- url     : https://prove2.me/theorems/5c6ad820-686b-5302-924b-1148e1607233
-- title:
--   Slab 02 (17 / 50,2 / 5) small $W_1$
-- statement:
--   ## Interior slab $02$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[17 / 50,2 / 5]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab02SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 17 / 50 ≤ ρ → ρ ≤ 2 / 5 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
