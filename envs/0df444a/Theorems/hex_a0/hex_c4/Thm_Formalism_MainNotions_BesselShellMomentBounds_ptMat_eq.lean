-- Prove2me | Theorems.hex_a0.hex_c4.Thm_Formalism_MainNotions_BesselShellMomentBounds_ptMat_eq
-- name    : Formalism.MainNotions.BesselShellMomentBounds.ptMat_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:53:04.217092+00:00
-- url     : https://prove2.me/theorems/a0c4500a-9ee3-55c6-8c93-3d6a8f099c53
-- title:
--   Bessel Shell Moment Bounds: pt Mat eq
-- statement:
--   The Bessel Shell Moment Bounds construction uses the pt Mat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L96-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L96-L112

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
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
variable {K : Type} [Field K]
variable {d : ℕ}

theorem Formalism.MainNotions.BesselShellMomentBounds.ptMat_eq (γ : Point K d) : ptMat γ = blockAntidiagonalMatrix (toComp γ) (toT γ) := by sorry
