-- Prove2me | Theorems.hex_5a.hex_55.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_plus_rel
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.plus_rel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:50:03.298352+00:00
-- url     : https://prove2.me/theorems/5a55caf0-bf9a-5d16-a5e5-dc525d7bf92a
-- title:
--   Normal Form Relations: plus rel
-- statement:
--   The Normal Form Relations construction uses the plus rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L188-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L188-L213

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.plus_rel {R : SRel A A'} {I : Set ℂ} {L : LevelData A r} {L' : LevelData A' r} (hL : FnRel R L L')
    {f : FrameData S A} {f' : FrameData S A'} (h : FrRel R I f f') (hf : IsFrame L f) (hf' : IsFrame L' f')
    (a : S) {Y : ℂ} (hr : star Y = Y) (hY : Y ∈ f.inv) (hY1 : Y + 1 ∈ f.inv) :
    FrRel R I (f.plus L a Y) (f'.plus L' a Y) := by sorry
