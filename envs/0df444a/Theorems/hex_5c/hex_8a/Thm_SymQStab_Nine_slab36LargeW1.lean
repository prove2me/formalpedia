-- Prove2me | Theorems.hex_5c.hex_8a.Thm_SymQStab_Nine_slab36LargeW1
-- name    : SymQStab.Nine.slab36LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:52.033323+00:00
-- url     : https://prove2.me/theorems/5c8a66fa-e8f7-5cff-9b8a-cb8476aef9c0
-- title:
--   Slab 36 (9 / 10,15 / 16) large $W_1$
-- statement:
--   ## Interior slab $36$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[9 / 10,15 / 16]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab36LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 9 / 10 ≤ ρ → ρ ≤ 15 / 16 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
