-- Prove2me | Theorems.hex_a9.hex_fc.Thm_MFInterchange_F0_lattice_approx
-- name    : MFInterchange.F0_lattice_approx
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T03:38:28.172558+00:00
-- url     : https://prove2.me/theorems/a9fc0503-283b-515e-a508-9e412a621a67
-- title:
--   Lattice approximation of the maximal free energy by Young-diagram profiles
-- statement:
--   Fix $d\ge 2$ and $\beta>0$. Let $F_\beta(x)=\frac{\beta}{2}\sum_i x_i^2+\sum_i(-x_i\log x_i)$ on the ordered simplex $\Delta^\downarrow_d=\{x_1\ge\dots\ge x_d\ge 0,\ \sum x_i=1\}$ and $F_0=\sup_{\Delta^\downarrow_d}F_\beta$. For a Young diagram $\lambda\vdash n$ with at most $d$ rows let $x_\lambda=(\lambda_1/n,\dots,\lambda_d/n)\in\Delta^\downarrow_d$. Then there is $C>0$ such that for all $n\ge 2$: (i) $F_\beta(x_\lambda)\le F_0$ for every $\lambda$, and (ii) some $\mu\vdash n$ with at most $d$ rows satisfies $F_\beta(x_\mu)\ge F_0-C\log n/n$. Proof idea: $F_0$ is attained at a maximiser $m$ (compactness); round $n m$ to an integer partition $\mu$ with $\|x_\mu-m\|_1\le 2(d-1)/n$ while keeping rows ordered, and use the modulus of continuity $|{-a\log a}+b\log b|\le -|a-b|\log|a-b|$ (for $|a-b|\le 1/2$) of the entropy plus the Lipschitz quadratic term.

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

theorem F0_lattice_approx (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∀ lam : Omega d n, Fβ β (xOf lam) ≤ F0 d β) ∧
      ∃ μ : Omega d n, F0 d β - C * Real.log n / n ≤ Fβ β (xOf μ) := by sorry

end MFInterchange
