-- Prove2me | Theorems.hex_7f.hex_a8.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_add__733d85f44540
-- name    : P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_add__733d85f44540
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:35.123156+00:00
-- url     : https://prove2.me/theorems/7fa805fc-bf99-5cb2-86f7-ba8cea0861f5
-- title:
--   P2 M Formalism Fourier Decay Alt P Normal Form Relations io add  733d85f44540: P2 M Formalism Fourier Decay Alt P Normal Form Relations io add  733d85f44540
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Normal Form Relations io add  733d85f44540 construction uses the P2 M Formalism Fourier Decay Alt P Normal Form Relations io add  733d85f44540 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L382-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L382-L382

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
omit [StarRing A] [Algebra ℂ A]

theorem P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_add__733d85f44540 (x y : A) : (io x : SlopeTestRemainingChoices S A) + io y = io (x + y) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NormalFormRelations».«io_add'» := P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_add__733d85f44540
