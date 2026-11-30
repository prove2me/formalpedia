-- Prove2me | Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
-- name    : Formalism.MainNotions.S.ThB.LocOk.to0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:09:34.677055+00:00
-- url     : https://prove2.me/theorems/9956ecae-8b99-5f18-be57-e4cfe2283883
-- title:
--   Loc Ok: to0
-- statement:
--   The Loc Ok construction uses the to0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LeadMinorK.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LeadMinorK.lean#L82-L84

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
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
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.BasicNotions

theorem Formalism.MainNotions.S.ThB.LocOk.to0 {D : D7} {Ch Cg : ℝ} {L : LocBessel D.R.k D.R.rS} {lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ}
    {ka b κ : ℝ} (h : LocOk D Ch Cg L lam0 ka b κ) : LocOk0 D Ch Cg L lam0 ka b κ := by sorry
