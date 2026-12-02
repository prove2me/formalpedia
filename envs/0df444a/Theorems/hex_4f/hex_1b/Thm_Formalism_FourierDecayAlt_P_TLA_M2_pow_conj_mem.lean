-- Prove2me | Theorems.hex_4f.hex_1b.Thm_Formalism_FourierDecayAlt_P_TLA_M2_pow_conj_mem
-- name    : Formalism.FourierDecayAlt.P.TLA.M2.pow_conj_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:00:59.716857+00:00
-- url     : https://prove2.me/theorems/4f1bdf70-3536-570b-9276-6768e23255b9
-- title:
--   M2: pow conj mem
-- statement:
--   The M2 construction uses the pow conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L466-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L466-L474

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.TLA.M2.pow_conj_mem {st : Start A} {X φ τ Wi W : SlopeTestRemainingChoices S A}
    (hstep : ∀ M ∈ dSpan st X φ τ, Wi * M * W ∈ dSpan st X φ τ) (N : ℕ) {M : SlopeTestRemainingChoices S A}
    (hM : M ∈ dSpan st X φ τ) : Wi ^ N * M * W ^ N ∈ dSpan st X φ τ := by sorry
