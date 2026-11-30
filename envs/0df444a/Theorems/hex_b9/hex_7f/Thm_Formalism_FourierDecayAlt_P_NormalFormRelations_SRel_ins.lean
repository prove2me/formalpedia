-- Prove2me | Theorems.hex_b9.hex_7f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_ins
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.ins
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:01:57.838833+00:00
-- url     : https://prove2.me/theorems/b97ff3a1-b7fc-53fb-9f84-f8589311ae64
-- title:
--   SRel: ins
-- statement:
--   The SRel construction uses the ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L90-L92

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
open Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] (R : SRel A A')
variable {R}
variable (R)
variable {R}
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.ins (a : S) {M : M2 (SlopeTestRemainingChoices S A)} {M' : M2 (SlopeTestRemainingChoices S A')} (h : ((R.mat (Ix S)).mat (Fin 2)).r M M') :
    (R.mat (Ix S)).r (Wd.ins a M) (Wd.ins a M') := by sorry
