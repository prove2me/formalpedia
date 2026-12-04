-- Prove2me | Theorems.hex_d0.hex_d3.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_algMap
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.algMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:49:51.694659+00:00
-- url     : https://prove2.me/theorems/d0d36d9d-bc7d-5184-9666-71751d5b7829
-- title:
--   SRel: alg Map
-- statement:
--   The SRel construction uses the alg Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L48-L49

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.algMap (c : ℂ) : R.r (algebraMap ℂ A c) (algebraMap ℂ A' c) := by sorry
