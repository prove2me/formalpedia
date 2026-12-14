-- Prove2me | Theorems.hex_88.hex_6a.Thm_SymQStab_Nine_slab05LargeW1
-- name    : SymQStab.Nine.slab05LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:09.299294+00:00
-- url     : https://prove2.me/theorems/886a9ffd-6156-5f09-8294-95737ef70778
-- title:
--   Slab 05 (99 / 200, 257 / 500) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $05$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[99 / 200,257 / 500]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab05` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab05LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 99 / 200 ≤ ρ → ρ ≤ 257 / 500 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
