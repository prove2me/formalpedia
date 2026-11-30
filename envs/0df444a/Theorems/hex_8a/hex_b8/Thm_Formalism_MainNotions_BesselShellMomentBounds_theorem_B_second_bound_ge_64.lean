-- Prove2me | Theorems.hex_8a.hex_b8.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_second_bound_ge_64
-- name    : Formalism.MainNotions.BesselShellMomentBounds.theorem_B_second_bound_ge_64
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:18.584195+00:00
-- url     : https://prove2.me/theorems/8ab880f8-02d2-5ecd-89d2-d8e7731767cf
-- title:
--   Bessel Shell Moment Bounds: theorem B second bound ge 64
-- statement:
--   The Bessel Shell Moment Bounds construction uses the theorem B second bound ge 64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L300-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L300-L304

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
open Finset NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.theorem_B_second_bound_ge_64 (D : D7) (C : ℝ) (hC : 64 ≤ C) : Formalism.MainNotions.OnePlaceEstimates.PathWeightComponents D C := by sorry
