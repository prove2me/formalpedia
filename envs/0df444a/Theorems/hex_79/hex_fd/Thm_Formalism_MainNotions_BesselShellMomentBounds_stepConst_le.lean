-- Prove2me | Theorems.hex_79.hex_fd.Thm_Formalism_MainNotions_BesselShellMomentBounds_stepConst_le
-- name    : Formalism.MainNotions.BesselShellMomentBounds.stepConst_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:47:13.368767+00:00
-- url     : https://prove2.me/theorems/79fde113-0910-537e-955d-fc7427175dba
-- title:
--   Bessel Shell Moment Bounds: step Const le
-- statement:
--   The Bessel Shell Moment Bounds construction uses the step Const le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2630-L2715
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2630-L2715

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.stepConst_le (b ka T n Ch CA CQ C2 : ℝ) (r : ℕ) (hb : 2 ≤ b) (hn1 : 1 ≤ n) (hn : n ≤ b) (hka : 0 < ka)
    (hkab : ka ≤ b ^ Ch) (hT0 : 0 ≤ T) (hT : T ≤ b ^ (Ch * ((2 * r + 2 : ℕ) : ℝ))) (hCA : 0 ≤ CA) (hCQ : 1 ≤ CQ)
    (hC2 : 1 + 2 * |Ch| + CA + 3 * (Real.logb 2 CQ + 2) ≤ 2 * C2) :
    n * (T * ka ^ (2 * r) * b ^ CA) * n * (CQ * n * b) ^ (2 * (2 * r + 2) + 1) ≤
      (b ^ (C2 * ((2 * r + 2 : ℕ) : ℝ)) * (1 + 1 / ka) ^ (2 * r + 2)) ^ 2 := by sorry
