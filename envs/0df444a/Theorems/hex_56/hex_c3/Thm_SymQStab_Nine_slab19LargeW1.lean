-- Prove2me | Theorems.hex_56.hex_c3.Thm_SymQStab_Nine_slab19LargeW1
-- name    : SymQStab.Nine.slab19LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:16.052196+00:00
-- url     : https://prove2.me/theorems/56c3fa4f-654c-5c49-ac10-f586af71d43c
-- title:
--   Slab 19 (629 / 1000, 637 / 1000) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $19$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[629 / 1000,637 / 1000]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab19` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab19LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 629 / 1000 ≤ ρ → ρ ≤ 637 / 1000 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
