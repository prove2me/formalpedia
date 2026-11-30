-- Prove2me | Theorems.hex_87.hex_9d.Thm_Formalism_MainNotions_BesselShellMomentBounds_bessel_shell_statement_of_open
-- name    : Formalism.MainNotions.BesselShellMomentBounds.bessel_shell_statement_of_open
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:47:02.072232+00:00
-- url     : https://prove2.me/theorems/879de489-e809-5752-80d9-c3eb941a5831
-- title:
--   Bessel Shell Moment Bounds: bessel shell statement of open
-- statement:
--   The Bessel Shell Moment Bounds construction uses the bessel shell statement of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2756-L2772
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2756-L2772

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
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.bessel_shell_statement_of_open (D : D7) (Ch Aw Cu Cg Cq Cg' C1 CardSubmodulesOfIndexLePow C2 Cs Cb Cgf Cf : ℝ) (A : ℕ) (hCg : 2 ≤ Cg) (hCs : 0 ≤ Cs)
    (hC1 : 1 ≤ C1) (twice_smooth_le_first : 2 * Cs ≤ C1) (constant_log_relation : 0 ≤ CardSubmodulesOfIndexLePow) (hC2 : CardSubmodulesOfIndexLePow + (Real.logb 2 C1 + 4 + |Ch|) ≤ C2)
    (h : BesselShellOpenHypotheses D Ch Aw Cu Cg Cq Cg' C1 CardSubmodulesOfIndexLePow Cs Cb Cgf Cf A) : aux₃ D Ch Aw Cu Cg Cq Cg' C1 C2 Cb 64 Cgf Cf := by sorry
