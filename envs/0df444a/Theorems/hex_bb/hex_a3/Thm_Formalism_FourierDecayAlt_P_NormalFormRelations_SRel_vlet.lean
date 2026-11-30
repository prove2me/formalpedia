-- Prove2me | Theorems.hex_bb.hex_a3.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_vlet
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.vlet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:50:55.530466+00:00
-- url     : https://prove2.me/theorems/bba30838-b90d-411a-b4b2-11f915acb874
-- title:
--   SRel: vlet
-- statement:
--   The SRel construction uses the vlet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L109-L114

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.vlet {σ : Wd.Site A} {σ' : Wd.Site A'} (h : R.Site σ σ') (l : Letter ℂ S) :
    (R.mat (Ix S)).r (Wd.vlet σ l) (Wd.vlet σ' l) := by sorry
