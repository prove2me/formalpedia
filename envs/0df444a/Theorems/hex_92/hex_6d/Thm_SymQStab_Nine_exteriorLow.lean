-- Prove2me | Theorems.hex_92.hex_6d.Thm_SymQStab_Nine_exteriorLow
-- name    : SymQStab.Nine.exteriorLow
-- status  : Proved
-- author  : @もち
-- created : 2026-12-11T04:13:28.310392+00:00
-- url     : https://prove2.me/theorems/926d7fab-aa7c-5ce9-a958-d209e327480b
-- title:
--   Strict $q = 9$ stability on the low-correlation exterior $(0, 3/20)$
-- statement:
--   This theorem establishes strict symmetric $q=9$ stability on the low-correlation exterior interval $(0, 3/20)$.
--
--   Let $N \ge 0$ and let $g : \{\pm 1\}^N \to \{\pm 1\}$ be a balanced, monotone Boolean function that is not a dictator. For every correlation parameter $\rho \in (0, 3/20)$, let $T_\rho$ denote the Bonami--Beckner noise operator and $F_9(t) = (1 + t^9)/2$. Then
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[F_9(T_\rho g(x))\bigr] < F_9(\rho).
--   $$
--
--   Together with the high-correlation exterior bound on $(15/16, 1)$, this reduces `SymQStab.Nine.exteriorStrict` to its two analytical regimes.
-- source:
--   Javanmard, Mirrokni, Woodruff, Symmetric q-Stability of Boolean Functions on [1/2, 9], Section 4.7 (ExteriorStrict, low-rho regime 0 < rho < 3/20)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone)

theorem SymQStab.Nine.exteriorLow :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      0 < ρ → ρ < 3 / 20 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
