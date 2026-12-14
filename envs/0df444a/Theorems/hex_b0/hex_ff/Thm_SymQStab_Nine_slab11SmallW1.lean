-- Prove2me | Theorems.hex_b0.hex_ff.Thm_SymQStab_Nine_slab11SmallW1
-- name    : SymQStab.Nine.slab11SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:12.465484+00:00
-- url     : https://prove2.me/theorems/b0ff0cbd-29d4-572f-b7f3-f1b3728f2cc3
-- title:
--   Slab 11 (141 / 250, 143 / 250) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $11$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[141 / 250,143 / 250]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab11` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab11SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 141 / 250 ≤ ρ → ρ ≤ 143 / 250 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
