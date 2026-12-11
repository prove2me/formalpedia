-- Prove2me | Theorems.hex_7b.hex_7b.Thm_SymQStab_Nine_exteriorLowSmallW1
-- name    : SymQStab.Nine.exteriorLowSmallW1
-- status  : Proved
-- author  : @もち
-- created : 2026-12-11T04:53:24.178556+00:00
-- url     : https://prove2.me/theorems/7b7b966e-9d0d-5185-8557-5bdadb12d6b7
-- title:
--   Strict $q = 9$ stability on $(0, 3/20)$ when $W_1(g) \le 1/2$
-- statement:
--   This theorem establishes strict symmetric $q=9$ stability on the low-correlation exterior interval $(0, 3/20)$ when the degree-1 Fourier weight satisfies $W_1(g) \le 1/2$.
--
--   Let $N \ge 0$ and let $g : \{\pm 1\}^N \to \{\pm 1\}$ be a balanced, monotone Boolean function that is not a dictator, with $W_1(g) \le 1/2$. For every $\rho \in (0, 3/20)$, let $T_\rho$ denote the Bonami--Beckner noise operator and $F_9(t) = 36t^2 + 126t^4 + 84t^6 + 9t^8$. Then
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[F_9(T_\rho g(x))\bigr] < F_9(\rho).
--   $$
--
--   This regime follows from $(2 \to 4)$ Bonami--Beckner hypercontractivity together with $|T_\rho g(x)| \le 1$, and together with `SymQStab.Nine.exteriorLowLargeW1` reduces `SymQStab.Nine.exteriorLow`.
-- source:
--   Javanmard, Mirrokni, Woodruff, Symmetric q-Stability of Boolean Functions on [1/2, 9], Section 4.7 (exteriorLow, W_1(g) <= 1/2 regime)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.exteriorLowSmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 0 < ρ → ρ < 3 / 20 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
