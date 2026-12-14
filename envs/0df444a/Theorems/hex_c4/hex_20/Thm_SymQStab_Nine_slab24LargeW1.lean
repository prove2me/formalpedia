-- Prove2me | Theorems.hex_c4.hex_20.Thm_SymQStab_Nine_slab24LargeW1
-- name    : SymQStab.Nine.slab24LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:18.527469+00:00
-- url     : https://prove2.me/theorems/c420d87d-02ec-5cb3-b896-1069471daa74
-- title:
--   Slab 24 (669 / 1000, 169 / 250) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $24$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[669 / 1000,169 / 250]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab24` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab24LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 669 / 1000 ≤ ρ → ρ ≤ 169 / 250 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
