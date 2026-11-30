-- Prove2me | Theorems.hex_b0.hex_d4.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_pow__0277170cd78b
-- name    : P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_pow__0277170cd78b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:36.546129+00:00
-- url     : https://prove2.me/theorems/b0d49e20-1be9-5b12-b8da-21c120ef742f
-- title:
--   P2 M Formalism Fourier Decay Alt P Normal Form Relations io pow  0277170cd78b: P2 M Formalism Fourier Decay Alt P Normal Form Relations io pow  0277170cd78b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Normal Form Relations io pow  0277170cd78b construction uses the P2 M Formalism Fourier Decay Alt P Normal Form Relations io pow  0277170cd78b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L385-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L385-L385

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

theorem P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_pow__0277170cd78b (x : A) (n : ℕ) : (io x : SlopeTestRemainingChoices S A) ^ n = io (x ^ n) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NormalFormRelations».«io_pow'» := P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_pow__0277170cd78b
