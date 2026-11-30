-- Prove2me | Theorems.hex_48.hex_dc.Thm_Formalism_MainNotions_BesselShellMomentBounds_shell_bounds_of_four_clauses
-- name    : Formalism.MainNotions.BesselShellMomentBounds.shell_bounds_of_four_clauses
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:09:25.808213+00:00
-- url     : https://prove2.me/theorems/48dc66c1-47a4-5756-a0ba-a01cb0fefcbe
-- title:
--   Bessel Shell Moment Bounds: shell bounds of four clauses
-- statement:
--   The Bessel Shell Moment Bounds construction uses the shell bounds of four clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1687-L1717
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L1687-L1717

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

theorem Formalism.MainNotions.BesselShellMomentBounds.shell_bounds_of_four_clauses (D : D7) (Ch Cg Cq C1 C2 : ℝ) (hLow : LowestKTypeRightInvariant D Ch Cg) (ha : ShellMomentBound D Ch Cg Cq C1 C2)
    (hb : ShellEnergyBound D Ch Cg Cq C1) (hc : ShellLowestCoordinateBound D) (hd : ShellTailBound D Ch Cg Cq C1 C2) : SubmultiplicativeLocalNorm D Ch Cg Cq C1 C2 := by sorry
