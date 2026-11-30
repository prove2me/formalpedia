-- Prove2me | Theorems.hex_c5.hex_04.Thm_Formalism_MainNotions_TheoremBConstants_sum_weighted_point_counts_le_cube
-- name    : Formalism.MainNotions.TheoremBConstants.sum_weighted_point_counts_le_cube
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:45:21.294049+00:00
-- url     : https://prove2.me/theorems/c5047f26-6337-458a-bb69-21d9240b4619
-- title:
--   Theorem BConstants: sum weighted point counts le cube
-- statement:
--   The Theorem BConstants construction uses the sum weighted point counts le cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L957-L975
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L957-L975

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds

theorem Formalism.MainNotions.TheoremBConstants.sum_weighted_point_counts_le_cube (D : D7) (Aw Cb2 : ℝ) (hAw : 0 ≤ Aw) (h : 0 ≤ Cb2) :
    ((∑ l, NQ D (AQ D Cb2) (Aw * ((D.R.rS : ℝ) + 1) ^ 2) l : ℕ) : ℝ) ≤
      (1 + Aw + Cb2) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 := by sorry
