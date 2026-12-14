-- Prove2me | Theorems.hex_6e.hex_28.Thm_SymQStab_Nine_slab06LargeW1
-- name    : SymQStab.Nine.slab06LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:08.846589+00:00
-- url     : https://prove2.me/theorems/6e28a203-5f16-5cd4-8343-c43fbece812b
-- title:
--   Slab 06 (257 / 500, 53 / 100) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $06$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[257 / 500,53 / 100]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab06` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab06LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 257 / 500 ≤ ρ → ρ ≤ 53 / 100 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
