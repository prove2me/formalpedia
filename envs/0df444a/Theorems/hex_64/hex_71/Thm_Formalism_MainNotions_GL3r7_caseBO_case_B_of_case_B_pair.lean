-- Prove2me | Theorems.hex_64.hex_71.Thm_Formalism_MainNotions_GL3r7_caseBO_case_B_of_case_B_pair
-- name    : Formalism.MainNotions.GL3r7.caseBO.case_B_of_case_B_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:50.983663+00:00
-- url     : https://prove2.me/theorems/6471662c-0c54-5dec-8724-12a7c22dcbf8
-- title:
--   case BO: case B of case B pair
-- statement:
--   The case BO construction uses the case B of case B pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StatementTranslationInvariantSeventh.lean#L425-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StatementTranslationInvariantSeventh.lean#L425-L430

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_04.hex_17.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFamilyConstant
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3r7
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.FormalGroupJets Formalism.MainNotions.StandardLatticesGL3 Classical

theorem Formalism.MainNotions.GL3r7.caseBO.case_B_of_case_B_pair {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {e : FamE D} {l : ℕ} [Fact l.Prime]
    {lam : Qbar →+* ℂ_[l]} {ep : ℂ_[l]} (h : caseBO D cc δ e lam ep) :
    TheoremBEvenRanks D (tor0 D cc δ) e lam ep := by sorry
