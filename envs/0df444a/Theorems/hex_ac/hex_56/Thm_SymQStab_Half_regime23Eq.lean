-- Prove2me | Theorems.hex_ac.hex_56.Thm_SymQStab_Half_regime23Eq
-- name    : SymQStab.Half.regime23Eq
-- status  : Open
-- author  : @もち
-- created : 2026-12-11T04:14:25.392211+00:00
-- url     : https://prove2.me/theorems/ac56ee62-ff55-5956-9461-5a0c3a2e406a
-- title:
--   Equality characterization for $q = 1/2$ stability on $(1/4, R_{\mathrm{old}}]$
-- statement:
--   This theorem characterizes the equality cases of the symmetric $q=1/2$ stability inequality for bounded balanced functions on the intermediate correlation range $1/4 < |\rho| \le R_{\mathrm{old}}$.
--
--   Let $N \ge 0$, let $f : \{\pm 1\}^N \to [-1, 1]$ be balanced, and let $\rho \in \mathbb{R}$ satisfy $1/4 < |\rho| \le R_{\mathrm{old}}$. Write $\Delta(\rho, f)$ for the $q=1/2$ stability deficit (`deficit ρ f`). Then
--
--   $$
--   \Delta(\rho, f) = 0 \iff f \text{ is a dictator}.
--   $$
--
--   Combined with `SymQStab.Half.regime1Eq` for $|\rho| \le 1/4$, this establishes `SymQStab.Half.lowMidBoundedEq` (`HalfOrderOldEquality`).
-- source:
--   Javanmard, Mirrokni, Woodruff, Symmetric q-Stability of Boolean Functions on [1/2, 9], Section 4.3--4.4 (HalfOrderOldEquality on 1/4 < |rho| <= R_old)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (IsBalanced IsBounded IsDictator deficit)
open SymQStab.Structure (R_old)

theorem SymQStab.Half.regime23Eq :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 1 / 4 < |ρ| → |ρ| ≤ R_old →
      (deficit ρ f = 0 ↔ IsDictator f) := by
  sorry
