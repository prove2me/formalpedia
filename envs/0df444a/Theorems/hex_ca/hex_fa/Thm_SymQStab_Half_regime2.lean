-- Prove2me | Theorems.hex_ca.hex_fa.Thm_SymQStab_Half_regime2
-- name    : SymQStab.Half.regime2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:53.371177+00:00
-- url     : https://prove2.me/theorems/cafa4589-5aa2-50a5-a7cd-7afe2b5cec66
-- title:
--   Regime II: semigroup continuation of the half-order inequality down to |rho| = 1/4
-- statement:
--   ## Regime II: the semigroup continuation $1/4 \le |\rho| \le 27/50$ (Section 4.3)
--
--   If the half-order deficit is non-negative for every balanced bounded function on the anchor band $13/25 \le |\rho| \le 27/50$, then it is non-negative on the whole band $1/4 \le |\rho| \le 27/50$.
--
--   The proof propagates the sign of $\Delta_\rho(f)$ downwards in $\rho$ along the continuous noise semigroup, starting from the anchor $\rho_0 = 27/50$ certified by Regime III. If a non-dictator crossed zero, at the crossing point one would have both $\Delta_\rho(f) = 0$ and the derivative of the deficit at least zero, forcing its weighted Dirichlet energy to be at most that of a dictator; the technical obstacle is that the second derivative of $D$ blows up at the endpoints, overcome by a desingularising calibration map.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.regime2 :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 13 / 25 ≤ |ρ| → |ρ| ≤ 27 / 50 → 0 ≤ deficit ρ f) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 1 / 4 ≤ |ρ| → |ρ| ≤ 27 / 50 → 0 ≤ deficit ρ f) := by
  sorry
