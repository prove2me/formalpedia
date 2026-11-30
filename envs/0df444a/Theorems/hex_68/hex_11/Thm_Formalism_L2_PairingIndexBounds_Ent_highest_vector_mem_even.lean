-- Prove2me | Theorems.hex_68.hex_11.Thm_Formalism_L2_PairingIndexBounds_Ent_highest_vector_mem_even
-- name    : Formalism.L2.PairingIndexBounds.Ent.highest_vector_mem_even
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:23:17.523534+00:00
-- url     : https://prove2.me/theorems/6811aec0-4495-54d1-b3bb-edf542c5a616
-- title:
--   Ent: highest vector mem even
-- statement:
--   The Ent construction uses the highest vector mem even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/HighestVectorFullHolds.lean#L157-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/HighestVectorFullHolds.lean#L157-L160

import Definitions.hex_08.hex_c1.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_UnitColsZero
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open UnitColumnMinors

theorem Formalism.L2.PairingIndexBounds.Ent.highest_vector_mem_even : HvMemE := by sorry
