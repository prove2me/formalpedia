-- Prove2me | Theorems.hex_ca.hex_61.Thm_TuzaBelowEightThirds_Tuza_Counts_private_bound
-- name    : TuzaBelowEightThirds.Tuza.Counts.private_bound
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:28.035154+00:00
-- url     : https://prove2.me/theorems/ca61ae61-b840-5ddd-9048-2b14b0458414
-- title:
--   Simultaneous-Switch Averaging Bound on $T = Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}$
-- statement:
--   Let $I$ and $R$ be finite index types (with decidable equality on $I$) representing the toggled sources in $T = Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}$ and the unpaired-root occupancy rows, respectively. Let `c : Counts` record the global integer parameters $(k, \tau, a, p, m, u, v, j)$ with derived quantities $\eta = k - a - m$, $V = 3k - \tau - a - u + v$, and $B = k + (3k - \tau) + 6\eta - 2a - p - j$, and let $b, \lambda_{\mathrm{safe}}, v_T^{\mathrm{ex}} \in \mathbb{Z}$. Suppose `rows : R -> Row I` assigns each unpaired root a fixed, one-switch, or two-switch row, and suppose every switch state $w : I \to \mathrm{Bool}$ admits a valid `Census c b lam_safe v_T_ex rows w`. Then
--
--   $$0 \le B \qquad \text{and} \qquad 2(b + \lambda_{\mathrm{safe}}) \le V + v_T^{\mathrm{ex}} + j + 5B - 5\eta.$$
--
--   This theorem formalizes the abstract Boolean-cube averaging engine of Lemma 5.1. It holds without any independence assumption across distinct unpaired roots and remains valid even when the switch cube has dimension zero ($I$ empty), simultaneously certifying $0 \le B$ (needed for the baseline $8/3$ bound) and the switching inequality entering the $11$-slack dual elimination.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 5 (Lemma 5.1) / Tuza.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza

open TuzaBelowEightThirds TuzaBelowEightThirds.Tuza TuzaBelowEightThirds.Tuza.Counts
variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]
variable (c : Counts)

theorem TuzaBelowEightThirds.Tuza.Counts.private_bound (b lam_safe v_T_ex : ℤ) (rows : R → Row I)
    (data : ∀ w, Census c b lam_safe v_T_ex rows w) :
    0 ≤ c.B ∧ 2*(b + lam_safe) ≤ c.V + v_T_ex + c.j + 5*c.B - 5*c.eta := by sorry
