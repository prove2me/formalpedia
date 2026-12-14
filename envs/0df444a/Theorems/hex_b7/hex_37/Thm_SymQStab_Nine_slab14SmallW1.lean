-- Prove2me | Theorems.hex_b7.hex_37.Thm_SymQStab_Nine_slab14SmallW1
-- name    : SymQStab.Nine.slab14SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:12.682731+00:00
-- url     : https://prove2.me/theorems/b737412f-44a9-5eb8-985e-52901ccabb1e
-- title:
--   Slab 14 (147 / 250, 149 / 250) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $14$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[147 / 250,149 / 250]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab14` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab14SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 147 / 250 ≤ ρ → ρ ≤ 149 / 250 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
