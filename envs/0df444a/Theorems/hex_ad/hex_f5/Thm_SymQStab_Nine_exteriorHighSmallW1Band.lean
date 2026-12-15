-- Prove2me | Theorems.hex_ad.hex_f5.Thm_SymQStab_Nine_exteriorHighSmallW1Band
-- name    : SymQStab.Nine.exteriorHighSmallW1Band
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:14:59.606148+00:00
-- url     : https://prove2.me/theorems/adf5f4dc-95ce-556c-9c0b-08de77d474f0
-- title:
--   High-$\rho$ band $(15/16,9999/10000]$ with $W_1\le 1/2$
-- statement:
--   ## Exterior high-$\rho$ band below the ultra-tail, small $W_1$
--
--   For balanced monotone Boolean non-dictator $g$ with $W_1(g)\le 1/2$ and $\rho\in(15/16,9999/10000]$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.8

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.exteriorHighSmallW1Band :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 15 / 16 < ρ → ρ ≤ 9999 / 10000 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
