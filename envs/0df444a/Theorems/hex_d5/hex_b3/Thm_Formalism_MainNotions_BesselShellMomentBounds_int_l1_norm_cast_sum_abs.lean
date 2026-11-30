-- Prove2me | Theorems.hex_d5.hex_b3.Thm_Formalism_MainNotions_BesselShellMomentBounds_int_l1_norm_cast_sum_abs
-- name    : Formalism.MainNotions.BesselShellMomentBounds.int_l1_norm_cast_sum_abs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:09:07.770511+00:00
-- url     : https://prove2.me/theorems/d5b32aa8-5ae5-5087-96d7-e9d7eca8e916
-- title:
--   Bessel Shell Moment Bounds: int l1 norm cast sum abs
-- statement:
--   The Bessel Shell Moment Bounds construction uses the int l1 norm cast sum abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1166-L1167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1166-L1167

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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.P Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.int_l1_norm_cast_sum_abs {n : ℕ} (ν : Fin n → ℤ) : ∑ s, |(ν s : ℝ)| = (nat1 ν : ℝ) := by sorry
