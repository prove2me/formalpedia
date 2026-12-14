-- Prove2me | Theorems.hex_b8.hex_ff.Thm_SymQStab_Nine_slab30LargeW1
-- name    : SymQStab.Nine.slab30LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:20.55524+00:00
-- url     : https://prove2.me/theorems/b8ff5524-d855-5b02-b72d-81889e84f664
-- title:
--   Slab 30 (369 / 500, 189 / 250) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $30$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[369 / 500,189 / 250]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab30` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab30LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 369 / 500 ≤ ρ → ρ ≤ 189 / 250 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
