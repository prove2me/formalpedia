-- Prove2me | Theorems.hex_98.hex_15.Thm_P2M_Formalism_FourierDecayAlt_P_WordCorrespondence_arel_pow__c908a5287e3e
-- name    : P2M_Formalism_FourierDecayAlt_P_WordCorrespondence_arel_pow__c908a5287e3e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:04:24.560269+00:00
-- url     : https://prove2.me/theorems/9815baef-ab94-4fca-a90b-e5eee3128a45
-- title:
--   P2 M Formalism Fourier Decay Alt P Word Correspondence arel pow  c908a5287e3e: P2 M Formalism Fourier Decay Alt P Word Correspondence arel pow  c908a5287e3e
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Word Correspondence arel pow  c908a5287e3e construction uses the P2 M Formalism Fourier Decay Alt P Word Correspondence arel pow  c908a5287e3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ArelStar.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ArelStar.lean#L41-L43

import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_90.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ArelStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WordCorrespondence
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.PBH
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]

theorem P2M_Formalism_FourierDecayAlt_P_WordCorrespondence_arel_pow__c908a5287e3e {M : SlopeTestRemainingChoices S (Pr V)} {M' : SlopeTestRemainingChoices S (Pr V')} (h : ARel T M M') : ∀ n : ℕ, ARel T (M ^ n) (M' ^ n)
  := by sorry

alias «Formalism».«FourierDecayAlt».«P».«WordCorrespondence».«arel_pow'» := P2M_Formalism_FourierDecayAlt_P_WordCorrespondence_arel_pow__c908a5287e3e
