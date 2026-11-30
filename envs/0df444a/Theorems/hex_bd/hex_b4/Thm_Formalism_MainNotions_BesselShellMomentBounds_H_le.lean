-- Prove2me | Theorems.hex_bd.hex_b4.Thm_Formalism_MainNotions_BesselShellMomentBounds_H_le
-- name    : Formalism.MainNotions.BesselShellMomentBounds.H_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:12.392835+00:00
-- url     : https://prove2.me/theorems/bdb4e2fb-54ab-5fd8-a24c-be63e5f425fe
-- title:
--   Bessel Shell Moment Bounds: H le
-- statement:
--   The Bessel Shell Moment Bounds construction uses the H le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2053-L2075
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2053-L2075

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

theorem Formalism.MainNotions.BesselShellMomentBounds.H_le (b CardSubmodulesOfIndexLePow C2 E ka X : ℝ) (m r : ℕ) (hrm : r ≤ m) (hb : 1 ≤ b) (hka : 0 < ka) (hE : 0 ≤ E)
    (hC2 : CardSubmodulesOfIndexLePow + E ≤ C2) (hX : X ≤ b ^ E) :
    b ^ (CardSubmodulesOfIndexLePow * (m : ℝ)) * (1 + 1 / ka) ^ m * (max 1 X) ^ r ≤ b ^ (C2 * (m : ℝ)) * (1 + 1 / ka) ^ m := by sorry
