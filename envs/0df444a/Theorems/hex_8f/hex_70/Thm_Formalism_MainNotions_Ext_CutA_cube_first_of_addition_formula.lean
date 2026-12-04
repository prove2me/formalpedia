-- Prove2me | Theorems.hex_8f.hex_70.Thm_Formalism_MainNotions_Ext_CutA_cube_first_of_addition_formula
-- name    : Formalism.MainNotions.Ext.CutA.cube_first_of_addition_formula
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:13:37.435715+00:00
-- url     : https://prove2.me/theorems/8f70f80f-97a0-590d-99b6-6afb22503a6a
-- title:
--   Cut A: cube first of addition formula
-- statement:
--   The Cut A construction uses the cube first of addition formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/TheoremOfCubeOfAdditionFormulas.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/TheoremOfCubeOfAdditionFormulas.lean#L41-L42

import Definitions.hex_e8.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNormHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_16.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitZeroG
import Definitions.hex_0b.hex_45.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglTriFactor
import Definitions.hex_e7.hex_75.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglChordFactor
import Definitions.hex_fd.hex_a2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CubicExponentialFactor
import Definitions.hex_45.hex_89.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhiCubeOfFactor
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7

theorem Formalism.MainNotions.Ext.CutA.cube_first_of_addition_formula (D : Formalism.BasicNotions.D7) (hQ : PAdicSigmaAdditionFormula D) : cube2 D := by sorry
