-- Prove2me | Theorems.hex_a1.hex_60.Thm_Formalism_MainNotions_BesselShellMomentBounds_sl2_matrix_preserves_symplectic
-- name    : Formalism.MainNotions.BesselShellMomentBounds.sl2_matrix_preserves_symplectic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:47:14.11613+00:00
-- url     : https://prove2.me/theorems/a1607c86-5087-5a64-97d0-946d78d65cf5
-- title:
--   Bessel Shell Moment Bounds: sl2 matrix preserves symplectic
-- statement:
--   The Bessel Shell Moment Bounds construction uses the sl2 matrix preserves symplectic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L500-L503
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L500-L503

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
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.sl2_matrix_preserves_symplectic (s : ℂ) :
    (Formalism.MainNotions.OnePlaceEstimates.Umat s).transpose * !![0, 1; -1, 0] * Formalism.MainNotions.OnePlaceEstimates.Umat s = !![0, 1; -1, 0] := by sorry
