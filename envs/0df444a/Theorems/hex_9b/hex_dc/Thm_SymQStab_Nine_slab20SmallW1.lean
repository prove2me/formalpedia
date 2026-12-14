-- Prove2me | Theorems.hex_9b.hex_dc.Thm_SymQStab_Nine_slab20SmallW1
-- name    : SymQStab.Nine.slab20SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:16.427798+00:00
-- url     : https://prove2.me/theorems/9bdc80b9-16ea-5d69-9dda-e81c301ff2b8
-- title:
--   Slab 20 (637 / 1000, 129 / 200) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $20$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[637 / 1000,129 / 200]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab20` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab20SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 637 / 1000 ≤ ρ → ρ ≤ 129 / 200 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
