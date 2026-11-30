-- Prove2me | Theorems.hex_84.hex_da.Thm_ExplicitPNT_DusartTable1_Modules_TableMiddleRows
-- name    : ExplicitPNT.DusartTable1.Modules.TableMiddleRows
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-18T13:31:02.817997+00:00
-- url     : https://prove2.me/theorems/84daf2d8-9374-40e5-a553-cd0cc9f9a94a
-- title:
--   All twenty Dusart table rows with exponent at least 300
-- statement:
--   This collection groups the related fully proved estimates for all twenty Dusart table rows with exponent at least 300.
--
--   Write $E=2.718281828$. If $q\ge30$ is a natural number, $q\le b/10$, $\epsilon\ge0$, and $140\le\epsilon E^q$, then $|\psi(x)-x|\le\epsilon x$ for $x\ge e^b$.
--   This certifies the exact rows $b=300$ and $b=400$. It also proves all twenty rows with $b\ge300$:
--   $$x\ge e^b\ \Longrightarrow\ |\psi(x)-x|\le\epsilon x.$$
--   For any of the 39 table rows, its coefficient bounds the error for every $x\ge e^{500}$. On a row's original domain the same conclusion already holds once $x\ge e^{300}$. The nineteen smaller original domains are not asserted here.
--
--   **Formalization Note** The conjunction preserves the individually quantified hypotheses of each estimate. Zero sums use actual nontrivial zeta zeros, with analytic multiplicities, and the stated cutoff endpoints. No unproved RH or numerical zero certificate is asserted.
-- source:
--   Original complete Lean derivations recorded in dusart-table1-433, supporting TaoFivePrimes.dusart_table1_psi_bounds_for_log_four (8042dc39-d956-476c-a4d7-36d003a415aa). Numerical table: Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Table 1 and the explicit psi estimates, pp. 230–234, DOI 10.1007/s11139-016-9839-4. The additional bounds here are proved supporting variants, not quotations of unverified numerical inputs. Nonvanishing inputs are the accepted ExplicitPNT and TaoFivePrimes theorems and the accepted OAI.SevenEighths Hecke-to-zeta result. Abel summation and the complete smoothing definitions are reused from their published interfaces with their existing attribution.

import Definitions.hex_6e.hex_58.Def_DusartTable1ZeroRanges_433_20261018
import Definitions.hex_69.hex_4d.Def_DusartThetaTable1Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
open DusartSmoothing Complex Set MeasureTheory
open ExplicitPNT.DusartTable1

theorem ExplicitPNT.DusartTable1.Modules.TableMiddleRows :
(
    ∀ (b : ℝ) (q : ℕ) (ε : ℝ) (hq : 30 ≤ q)
    (hqb : (q : ℝ) ≤ b / 10) (hε : 0 ≤ ε)
    (hnum : (140 : ℝ) ≤ ε * (2718281828 / 10^9 : ℝ)^q)
    (x : ℝ) (hx : Real.exp b ≤ x),
    |Chebyshev.psi x - x| ≤ ε * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 300 ≤ x),
    |Chebyshev.psi x - x| ≤ (1404 / 10^14 : ℝ) * x
) ∧
(
    ∀ (x : ℝ) (hx : Real.exp 400 ≤ x),
    |Chebyshev.psi x - x| ≤ (1288 / 10^14 : ℝ) * x
) ∧
(
    ∀ (r : DusartThetaTable.Row) (hr : r ∈ DusartThetaTable.rows)
    (x : ℝ) (hx : Real.exp 500 ≤ x),
    |Chebyshev.psi x - x| ≤ (r.epsilon : ℝ) * x
) ∧
(
    ∀ (r : DusartThetaTable.Row) (hr : r ∈ DusartThetaTable.rows)
    (hb : 300 ≤ r.b) (x : ℝ) (hx : Real.exp (r.b : ℝ) ≤ x),
    |Chebyshev.psi x - x| ≤ (r.epsilon : ℝ) * x
) ∧
(
    ∀ (r : DusartThetaTable.Row) (hr : r ∈ DusartThetaTable.rows)
    (x : ℝ) (hx : Real.exp (r.b : ℝ) ≤ x) (h300 : Real.exp 300 ≤ x),
    |Chebyshev.psi x - x| ≤ (r.epsilon : ℝ) * x
) := by sorry
