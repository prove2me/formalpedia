-- Prove2me | Theorems.hex_8d.hex_de.Thm_Noncritical
-- name    : Noncritical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T20:31:21.181003+00:00
-- url     : https://prove2.me/theorems/8dde55d2-1573-4950-9162-bfbf77c5a9d8
-- title:
--   Noncritical: Noncritical
-- statement:
--   The paper's lem:noncritical (paper lines 154-162): for every `delta > 0` there are
--   `tau ∈ (0, 1/4)` and `C_delta < ∞`, depending only on `p, k, delta`, such that every
--   `p`-harmonic `v` on `B_1` with `‖v‖_{L^∞(B_1)} ≤ 1` and `|Dv(0)| > delta` satisfies
--   `‖v‖_{C^{k+1}(B_tau)} ≤ C_delta`.
--
--   The quantifier order is the paper's and is the whole point: `tau` and `C_delta` come BEFORE `v`.
--   That is the uniformity the compactness argument of section 2 needs and that the qualitative
--   Iwaniec-Manfredi regularity does not provide.
--
--   The proof is the paper's Schauder bootstrap on nested balls between `B_{2 tau}` and `B_tau`.
--   `GradientAnnulus` supplies `tau` and traps `Dv` in a convex set away from the origin;
--   `SmoothAwayFromCriticalInput` makes `v` smooth there, so the induction carries only
--   QUANTITATIVE bounds and no regularity; `DifferentiatedEqn` exhibits each directional derivative
--   `d_e v` as a weak solution of a linear divergence-form equation with coefficient field
--   `A x = D_xi A_p(Dv x)`; `FluxJacobianElliptic` gives that field explicit ellipticity constants
--   and bounded derivatives; `CoeffFieldBounds` gives it `C^{j,kappa}` control at no loss of order,
--   which is the step `norm_iteratedFDeriv_comp_le` cannot supply because a Holder seminorm is a
--   two-point difference; and `DivFormSchauderInput` then gains one order per round.
--
--   Source: https://github.com/na0b/phigherorder-lean/blob/1ab3890a96c86ab99822d51d99058a81269c2262/PHigherOrder/Noncritical.lean#L30-L262
-- source:
--   https://github.com/na0b/phigherorder-lean/blob/1ab3890a96c86ab99822d51d99058a81269c2262/PHigherOrder/Noncritical.lean#L30-L262

import Definitions.hex_d7.hex_cd.Def_PHigherOrder_BootstrapRound
import Definitions.hex_86.hex_a2.Def_PHigherOrder_CoeffFieldFromScalarBounds
import Definitions.hex_dd.hex_97.Def_PHigherOrder_DifferentiatedEqn
import Definitions.hex_f1.hex_ee.Def_PHigherOrder_DivFormSchauderInput
import Definitions.hex_20.hex_ad.Def_PHigherOrder_FluxFieldBootstrapRound
import Definitions.hex_38.hex_0d.Def_PHigherOrder_GradientFieldOrderShift
import Definitions.hex_82.hex_42.Def_PHigherOrder_GradientAnnulus
import Definitions.hex_a1.hex_a6.Def_PHigherOrder_PHarmRestrict
import Definitions.hex_4c.hex_bb.Def_PHigherOrder_PHarmWeakGradClassical
import Definitions.hex_81.hex_e2.Def_PHigherOrder_SmoothAwayFromCriticalInput
import Definitions.hex_f4.hex_c8.Def_PHigherOrder_Noncritical
import Theorems.hex_39.hex_fd.Thm_BootstrapRound
import Theorems.hex_03.hex_93.Thm_CoeffFieldFromScalarBounds
import Theorems.hex_16.hex_27.Thm_DifferentiatedEqn
import Theorems.hex_a4.hex_9a.Thm_FluxFieldBootstrapRound
import Theorems.hex_09.hex_fd.Thm_GradientAnnulus
import Theorems.hex_6f.hex_c9.Thm_GradientFieldOrderShift
import Theorems.hex_75.hex_05.Thm_PHarmRestrict
import Theorems.hex_d9.hex_d5.Thm_PHarmWeakGradClassical

set_option autoImplicit false

theorem Noncritical (p : ℝ) (hp : 1 < p) (hp2 : p < 2) (k : ℕ)
    (F : FirstOrderEstimateInput p) (hsm : SmoothAwayFromCriticalInput p)
    (hS : DivFormSchauderInput) (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 4 ∧ ∃ Cδ : ℝ, 0 < Cδ ∧
      ∀ (v : Plane → ℝ) (g : Plane → Plane), IsPHarm p (Metric.ball 0 1) v g →
        (∀ x ∈ Metric.ball (0 : Plane) 1, |v x| ≤ 1) → δ < ‖gradient v 0‖ →
        ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) v (Metric.ball 0 τ) ∧
          ∀ i ≤ k + 1, ∀ x ∈ Metric.ball (0 : Plane) τ,
            ‖iteratedFDeriv ℝ i v x‖ ≤ Cδ := by sorry
