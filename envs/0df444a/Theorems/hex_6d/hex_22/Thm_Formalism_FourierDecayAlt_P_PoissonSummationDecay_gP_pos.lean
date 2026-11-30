-- Prove2me | Theorems.hex_6d.hex_22.Thm_Formalism_FourierDecayAlt_P_PoissonSummationDecay_gP_pos
-- name    : Formalism.FourierDecayAlt.P.PoissonSummationDecay.gP_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:20:49.46584+00:00
-- url     : https://prove2.me/theorems/6d2299f7-8072-472e-813e-9bf96b45c8fe
-- title:
--   Poisson Summation Decay: g P pos
-- statement:
--   The Poisson Summation Decay construction uses the g P pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PoissonSummationDecay.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PoissonSummationDecay.lean#L128-L129

import Definitions.hex_2f.hex_45.Def_Formalism_HermitianCurvature_LevelRecursionCondNeeded
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Definitions.hex_7d.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonSummationDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PoissonSummationDecay
open Formalism.FourierDecayAlt.F7
open Finset Polynomial
open MeasureTheory Formalism.H
open scoped FourierTransform RealInnerProductSpace ENNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type} [Fintype ι]

theorem Formalism.FourierDecayAlt.P.PoissonSummationDecay.gP_pos (π : ι → V →L[ℝ] ℂ) (c : V) : 0 < gP π c := by sorry
