-- Prove2me | Theorems.hex_56.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_bi_52420d90a496
-- name    : P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_bi_52420d90a496
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:25:09.700048+00:00
-- url     : https://prove2.me/theorems/56092278-8c68-42a1-a093-a884ba6eee9d
-- title:
--   P2 M Formalism Fourier Decay Alt P Normal Form Relations c bi 52420d90a496: P2 M Formalism Fourier Decay Alt P Normal Form Relations c bi 52420d90a496
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Normal Form Relations c bi 52420d90a496 construction uses the P2 M Formalism Fourier Decay Alt P Normal Form Relations c bi 52420d90a496 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L62-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L62-L62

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
omit [StarRing A]
variable (L : LevelData A r)

theorem P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_bi_52420d90a496 : L.ζbi ∈ Subring.closure L.fns := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NormalFormRelations».«cζbi» := P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_bi_52420d90a496
