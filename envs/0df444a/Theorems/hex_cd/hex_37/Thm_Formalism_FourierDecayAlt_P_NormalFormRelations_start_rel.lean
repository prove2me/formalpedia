-- Prove2me | Theorems.hex_cd.hex_37.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_start_rel
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.start_rel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:20.343157+00:00
-- url     : https://prove2.me/theorems/cd37a6b5-625e-5fe3-949f-e407365a5d1c
-- title:
--   Normal Form Relations: start rel
-- statement:
--   The Normal Form Relations construction uses the start rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L246-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L246-L257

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
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A']
  [StarModule ℂ A'] {S : Type} [Fintype S] [DecidableEq S] {r : ℕ}
omit [StarModule ℂ A] [StarModule ℂ A']

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.start_rel {R : SRel A A'} (hR : R.InvClosed) {L : LevelData A r} {L' : LevelData A' r} (hL : FnRel R L L')
    {st : Start A} {st' : Start A'} (hs : IsLevelStart L st) (hs' : IsLevelStart L' st') (hq : st.q = st'.q)
    (hi : st.inv = st'.inv) (hQ : ∀ Y, star Y = Y → (R.mat (Fin 2)).r (st.QQ Y) (st'.QQ Y)) :
    FrRel R st.inv (st.frame : FrameData S A) (st'.frame : FrameData S A') := by sorry
