-- Prove2me | Theorems.hex_b8.hex_c6.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_bounds_of_one_steps
-- name    : Formalism.MainNotions.BesselShellMomentBounds.shell_bounds_of_one_steps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:02.907138+00:00
-- url     : https://prove2.me/theorems/b8c65813-0182-59d3-9f13-8bbbbc146b2e
-- title:
--   Bessel Shell Moment Bounds: shell bounds of one steps
-- statement:
--   The Bessel Shell Moment Bounds construction uses the shell bounds of one steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2574-L2579
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2574-L2579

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

theorem Formalism.MainNotions.BesselShellMomentBounds.shell_bounds_of_one_steps (D : D7) (Ch Cg Cq Cs C1 CardSubmodulesOfIndexLePow C2 : ℝ) (hCg : 1 ≤ Cg) (hCs : 0 ≤ Cs) (hC1 : 1 ≤ C1)
    (twice_smooth_le_first : 2 * Cs ≤ C1) (constant_log_relation : 0 ≤ CardSubmodulesOfIndexLePow) (hC2 : CardSubmodulesOfIndexLePow + (Real.logb 2 C1 + 4 + |Ch|) ≤ C2) (hSm : ShellSmooth D)
    (hMe : PhMeas D) (hLow : LowestKTypeRightInvariant D Ch Cg) (hsa : ShellMomentOneStep D Ch Cg Cq C1 CardSubmodulesOfIndexLePow) (hsb : ShellEnergyOneStep D Ch Cg Cq Cs) :
    SubmultiplicativeLocalNorm D Ch Cg Cq C1 C2 := by sorry
