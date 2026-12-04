-- Prove2me | Theorems.hex_65.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutMP_GrpMA_nlv_smulC
-- name    : Formalism.FourierDecayAlt.P.CutMP.GrpMA.nlv_smulC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:36:26.005552+00:00
-- url     : https://prove2.me/theorems/65e815bb-62b5-5276-bb1e-3f80160e72f7
-- title:
--   Grp MA: nlv smul C
-- statement:
--   The Grp MA construction uses the nlv smul C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JDRvStepAOfLvlA.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JDRvStepAOfLvlA.lean#L33-L39

import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_7f.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMTop
import Definitions.hex_a8.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JDRvStepAOfLvlA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.GrpMA
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem Formalism.FourierDecayAlt.P.CutMP.GrpMA.nlv_smulC (z z' : Fin (2 * r + k + 1) → ℂ) (l : Fin (r + 1)) (u : ℂ) :
    Formalism.FourierDecayAlt.P5.SmulC (E := X) (NLv k r z z' l u) := by sorry
