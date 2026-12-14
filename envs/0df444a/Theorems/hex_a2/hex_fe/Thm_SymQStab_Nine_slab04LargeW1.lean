-- Prove2me | Theorems.hex_a2.hex_fe.Thm_SymQStab_Nine_slab04LargeW1
-- name    : SymQStab.Nine.slab04LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:08.600263+00:00
-- url     : https://prove2.me/theorems/a2feb73b-da3d-59b1-b834-1232684678ad
-- title:
--   Slab 04 (93 / 200, 99 / 200) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $04$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[93 / 200,99 / 200]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab04` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab04LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 93 / 200 ≤ ρ → ρ ≤ 99 / 200 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
