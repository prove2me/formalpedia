-- Prove2me | Theorems.hex_ca.hex_8a.Thm_Formalism_MainNotions_TheoremBConstants_bp_mul
-- name    : Formalism.MainNotions.TheoremBConstants.bp_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:43.592121+00:00
-- url     : https://prove2.me/theorems/ca8ab31f-2895-50b4-ab4a-7ee6a77f91d4
-- title:
--   Theorem BConstants: bp mul
-- statement:
--   The Theorem BConstants construction uses the bp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L676-L679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L676-L679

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
variable {b : ℝ}

theorem Formalism.MainNotions.TheoremBConstants.bp_mul (hb : 0 < b) {a c x y : ℝ} (ha : a ≤ b ^ x) (hc : c ≤ b ^ y) (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) :
    a * c ≤ b ^ (x + y) := by sorry
