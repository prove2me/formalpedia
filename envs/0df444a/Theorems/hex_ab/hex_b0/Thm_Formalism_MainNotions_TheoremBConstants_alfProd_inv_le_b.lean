-- Prove2me | Theorems.hex_ab.hex_b0.Thm_Formalism_MainNotions_TheoremBConstants_alfProd_inv_le_b
-- name    : Formalism.MainNotions.TheoremBConstants.alfProd_inv_le_b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:43.579821+00:00
-- url     : https://prove2.me/theorems/abb05cd2-a85f-5500-844c-715438324615
-- title:
--   Theorem BConstants: alf Prod inv le b
-- statement:
--   The Theorem BConstants construction uses the alf Prod inv le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L779-L790
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L779-L790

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

theorem Formalism.MainNotions.TheoremBConstants.alfProd_inv_le_b (D : D7) (Ch b : ℝ) (hCh : 0 ≤ Ch) (hb : 2 ≤ b) (hka : 0 < kaRe D)
    (hk2 : (kaRe D)⁻¹ ≤ b ^ Ch) (n : ℕ) (hn : n ≤ D.R.rS + 1) :
    (((∏ i : Fin n, alf D i) ^ 2) ^ 2)⁻¹ ≤ b ^ ((3 + Ch) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) := by sorry
