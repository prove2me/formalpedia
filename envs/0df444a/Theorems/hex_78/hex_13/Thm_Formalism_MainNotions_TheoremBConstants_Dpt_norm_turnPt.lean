-- Prove2me | Theorems.hex_78.hex_13.Thm_Formalism_MainNotions_TheoremBConstants_Dpt_norm_turnPt
-- name    : Formalism.MainNotions.TheoremBConstants.Dpt_norm_turnPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:30:41.534538+00:00
-- url     : https://prove2.me/theorems/78131588-2b4c-5bce-ac6d-a2afbcf126ef
-- title:
--   Theorem BConstants: Dpt norm turn Pt
-- statement:
--   The Theorem BConstants construction uses the Dpt norm turn Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L931-L936
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L931-L936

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

theorem Formalism.MainNotions.TheoremBConstants.Dpt_norm_turnPt {r : ℕ} (p : Point ℂ (r + 1)) (l : Fin (r + 1)) :
    ‖Dpt (Pv.Frames.turnPt p) l‖ = ‖Dpt p l‖ := by sorry
