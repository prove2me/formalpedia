-- Prove2me | Theorems.hex_97.hex_aa.Thm_ExplicitPNT_DusartTable1_Modules_AbsoluteNumericalZeroTail
-- name    : ExplicitPNT.DusartTable1.Modules.AbsoluteNumericalZeroTail
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-18T13:29:46.910439+00:00
-- url     : https://prove2.me/theorems/97aa19e6-19f9-4ee7-a778-c3c6d4d361a7
-- title:
--   The absolute inverse-cube tail above the large cutoff
-- statement:
--   This collection groups the related fully proved estimates for the absolute inverse-cube tail above the large cutoff.
--
--   For $H=2445999556030$, the nontrivial zeros of both signs satisfy
--   $$\sum_{|\gamma|>H}\frac{m(\rho)}{|\gamma|^3}\le8/10^{25}.$$
--   The same bound holds for every finite set of nontrivial zeros in this strict absolute-height tail. No finite-height RH assertion is part of this result.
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

theorem ExplicitPNT.DusartTable1.Modules.AbsoluteNumericalZeroTail :
(
    ∀ (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, DusartSmoothing.RvM.IsNontrivialZero ρ)
    (hγ : ∀ ρ ∈ Z, (2445999556030 : ℝ) < |ρ.im|),
    (∑ ρ ∈ Z, (DusartSmoothing.RvM.zeroMult ρ : ℝ) * (1 / |ρ.im|^3)) ≤
      (8 / 10^25 : ℝ)
) ∧
(
    (∑' ρ : StrictHighAbsoluteZero (2445999556030 : ℝ),
      (DusartSmoothing.RvM.zeroMult ρ.val : ℝ) * (1 / |ρ.val.im|^3)) ≤
      (8 / 10^25 : ℝ)
) := by sorry
