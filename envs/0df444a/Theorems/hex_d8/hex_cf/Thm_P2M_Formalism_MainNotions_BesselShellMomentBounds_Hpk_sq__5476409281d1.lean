-- Prove2me | Theorems.hex_d8.hex_cf.Thm_P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_sq__5476409281d1
-- name    : P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_sq__5476409281d1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:52:54.974832+00:00
-- url     : https://prove2.me/theorems/d8cf6da2-f97f-5a90-aac5-e02e51281487
-- title:
--   P2 M Formalism Main Notions Bessel Shell Moment Bounds Hpk sq  5476409281d1: P2 M Formalism Main Notions Bessel Shell Moment Bounds Hpk sq  5476409281d1
-- statement:
--   The P2 M Formalism Main Notions Bessel Shell Moment Bounds Hpk sq  5476409281d1 construction uses the P2 M Formalism Main Notions Bessel Shell Moment Bounds Hpk sq  5476409281d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1742-L1743
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1742-L1743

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
variable {k r : ℕ}
local notation "NN" => 2 * r + k + 1

theorem P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_sq__5476409281d1 (k r : ℕ) : Hpk k r * Hpk k r = 1 := by sorry

alias «Formalism».«MainNotions».«BesselShellMomentBounds».«Hpk_sq'» := P2M_Formalism_MainNotions_BesselShellMomentBounds_Hpk_sq__5476409281d1
