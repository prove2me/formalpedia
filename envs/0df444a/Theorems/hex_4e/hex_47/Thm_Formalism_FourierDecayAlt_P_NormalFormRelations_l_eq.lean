-- Prove2me | Theorems.hex_4e.hex_47.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_l_eq
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.l_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:48:55.462826+00:00
-- url     : https://prove2.me/theorems/4e476fae-17a4-5312-b175-127ebdc29aa2
-- title:
--   Normal Form Relations: l eq
-- statement:
--   The Normal Form Relations construction uses the l eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L152-L159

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
omit [StarModule ℂ A]

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.l_eq {L : LevelData A r} {f : FrameData S A} (hf : IsFrame L f) {Y : ℂ} (hY : Y ∈ f.inv)
    (hY1 : Y + 1 ∈ f.inv) : f.l L Y = f.xi Y * io L.GGi * (f.F * f.TT Y 1 0) * f.Fi := by sorry
