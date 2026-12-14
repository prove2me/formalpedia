-- Prove2me | Theorems.hex_51.hex_01.Thm_SymQStab_Nine_slab33LargeW1
-- name    : SymQStab.Nine.slab33LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:22.851392+00:00
-- url     : https://prove2.me/theorems/5101ce18-d21f-560b-9eae-36ac06fd6aaa
-- title:
--   Slab 33 (4 / 5, 41 / 50) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $33$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[4 / 5,41 / 50]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab33` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab33LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 4 / 5 ≤ ρ → ρ ≤ 41 / 50 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
