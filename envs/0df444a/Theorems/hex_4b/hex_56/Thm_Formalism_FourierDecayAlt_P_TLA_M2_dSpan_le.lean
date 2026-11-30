-- Prove2me | Theorems.hex_4b.hex_56.Thm_Formalism_FourierDecayAlt_P_TLA_M2_dSpan_le
-- name    : Formalism.FourierDecayAlt.P.TLA.M2.dSpan_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:29:45.443581+00:00
-- url     : https://prove2.me/theorems/4b5679fd-07b8-429b-b94d-676ebfb868e1
-- title:
--   M2: d Span le
-- statement:
--   The M2 construction uses the d Span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L284-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L284-L311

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

theorem Formalism.FourierDecayAlt.P.TLA.M2.dSpan_le {st : Start A} {X φ τ : SlopeTestRemainingChoices S A} {T : Submodule ℂ (SlopeTestRemainingChoices S A)} (f : SlopeTestRemainingChoices S A → SlopeTestRemainingChoices S A)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hsm : ∀ (z : ℂ) a, ∃ z' : ℂ, f (z • a) = z' • f a)
    (h1 : ∀ α β γ, kMat st α → kMat st β → kMat st γ → f (α * (X * β - β * X) * γ) ∈ T)
    (h2 : ∀ γ, kMat st γ → f (φ * γ) ∈ T) (h3 : ∀ γ, kMat st γ → f (φ * τ * γ) ∈ T)
    {M : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X φ τ) : f M ∈ T := by sorry
