-- Prove2me | Theorems.hex_d1.hex_b5.Thm_P2M_Formalism_FourierDecayAlt_P_WordCorrespondence_arel_star__1d98c136af60
-- name    : P2M_Formalism_FourierDecayAlt_P_WordCorrespondence_arel_star__1d98c136af60
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:35.900135+00:00
-- url     : https://prove2.me/theorems/d1b5efd3-19ef-5903-b80f-3c6fe59fb7eb
-- title:
--   P2 M Formalism Fourier Decay Alt P Word Correspondence arel star  1d98c136af60: P2 M Formalism Fourier Decay Alt P Word Correspondence arel star  1d98c136af60
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Word Correspondence arel star  1d98c136af60 construction uses the P2 M Formalism Fourier Decay Alt P Word Correspondence arel star  1d98c136af60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ArelStar.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ArelStar.lean#L36-L39

import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_90.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ArelStar
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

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

theorem P2M_Formalism_FourierDecayAlt_P_WordCorrespondence_arel_star__1d98c136af60 {M : SlopeTestRemainingChoices S (Pr V)} {M' : SlopeTestRemainingChoices S (Pr V')} (h : ARel T M M') : ARel T (star M) (star M') := by sorry

alias «Formalism».«FourierDecayAlt».«P».«WordCorrespondence».«arel_star'» := P2M_Formalism_FourierDecayAlt_P_WordCorrespondence_arel_star__1d98c136af60
