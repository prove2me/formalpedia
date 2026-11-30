-- Prove2me | Theorems.hex_c2.hex_d4.Thm_Auto_aux_scaledIteratedDeriv_le_maxUpTo
-- name    : Auto.aux_scaledIteratedDeriv_le_maxUpTo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:53:41.203139+00:00
-- url     : https://prove2.me/theorems/c2d43711-9da9-526c-beee-9b48d9b4c72e
-- title:
--   Auto: aux scaled Iterated Deriv le max Up To
-- statement:
--   For `Auto.meanValueBumpEstimate`, this controls each scaled
--    Fourier-side derivative by
--   the finite maximum used in the public theorem `meanValueBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4982-L5007
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4982-L5007

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_scaledIteratedDeriv_le_maxUpTo (N n : ℕ) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ N zeta) (hzetaSupport : HasCompactSupport zeta)
    (hn : n ≤ N) (xi : ℝ) :
    (2 * Real.pi)⁻¹ ^ n * ‖iteratedDeriv n zeta xi‖ ≤
      aux_maxUpTo
        (fun nu => (2 * Real.pi)⁻¹ ^ nu *
          sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu zeta u‖)) N := by sorry
