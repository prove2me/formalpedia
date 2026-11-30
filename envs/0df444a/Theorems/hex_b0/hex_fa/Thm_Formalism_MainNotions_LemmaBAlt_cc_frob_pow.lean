-- Prove2me | Theorems.hex_b0.hex_fa.Thm_Formalism_MainNotions_LemmaBAlt_cc_frob_pow
-- name    : Formalism.MainNotions.LemmaBAlt.cc_frob_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:35:55.513146+00:00
-- url     : https://prove2.me/theorems/b0fa5fe0-ee18-54bf-820a-b0117160035d
-- title:
--   Lemma BAlt: cc frob pow
-- statement:
--   The Lemma BAlt construction uses the cc frob pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LatticeCountingFormula.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LatticeCountingFormula.lean#L13-L23

import Definitions.hex_e2.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnOrder
import Definitions.hex_15.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LatticeCountingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime]

theorem Formalism.MainNotions.LemmaBAlt.cc_frob_pow (n : ℕ) (x : WF p f) :
    WittVector.constantCoeff (((WittVector.frobenius : WF p f →+* WF p f) ^ n) x) =
      (WittVector.constantCoeff x) ^ (p ^ n) := by sorry
