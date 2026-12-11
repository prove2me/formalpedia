-- Prove2me | Theorems.hex_6f.hex_d6.Thm_SymQStab_Nine_exteriorHigh
-- name    : SymQStab.Nine.exteriorHigh
-- status  : Open
-- author  : @もち
-- created : 2026-12-11T04:14:25.395573+00:00
-- url     : https://prove2.me/theorems/6fd6161e-23c0-51d5-92b7-0cf05323c3c7
-- title:
--   Strict $q = 9$ stability on the high-correlation exterior $(15/16, 1)$
-- statement:
--   This theorem establishes strict symmetric $q=9$ stability on the high-correlation exterior interval $(15/16, 1)$.
--
--   Let $N \ge 0$ and let $g : \{\pm 1\}^N \to \{\pm 1\}$ be a balanced, monotone Boolean function that is not a dictator. For every correlation parameter $\rho \in (15/16, 1)$, let $T_\rho$ denote the Bonami--Beckner noise operator and $F_9(t) = (1 + t^9)/2$. Then
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[F_9(T_\rho g(x))\bigr] < F_9(\rho).
--   $$
--
--   Together with the low-correlation exterior bound on $(0, 3/20)$, this reduces `SymQStab.Nine.exteriorStrict` to its two analytical regimes.
-- source:
--   Javanmard, Mirrokni, Woodruff, Symmetric q-Stability of Boolean Functions on [1/2, 9], Section 4.7 (ExteriorStrict, high-rho regime 15/16 < rho < 1)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone)

theorem SymQStab.Nine.exteriorHigh :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
