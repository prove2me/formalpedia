-- Prove2me | Theorems.hex_53.hex_fa.Thm_SymQStab_Nine_slab25LargeW1
-- name    : SymQStab.Nine.slab25LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:18.735036+00:00
-- url     : https://prove2.me/theorems/53fad237-012a-5dc7-a291-ba123515ccd8
-- title:
--   Slab 25 (169 / 250, 687 / 1000) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $25$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[169 / 250,687 / 1000]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab25` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab25LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 169 / 250 ≤ ρ → ρ ≤ 687 / 1000 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
