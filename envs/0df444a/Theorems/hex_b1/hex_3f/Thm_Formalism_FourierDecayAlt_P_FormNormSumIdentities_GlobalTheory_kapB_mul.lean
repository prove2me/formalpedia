-- Prove2me | Theorems.hex_b1.hex_3f.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_GlobalTheory_kapB_mul
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.GlobalTheory.kapB_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:14.762197+00:00
-- url     : https://prove2.me/theorems/b13f6153-4c30-5a7c-9038-39e0308be060
-- title:
--   Global Theory: kap B mul
-- statement:
--   The Global Theory construction uses the kap B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceOrbitalBlock.lean#L110-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceOrbitalBlock.lean#L110-L122

import Definitions.hex_8d.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOmBlock
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_7a.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOrbitalBlock
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities Formalism.FourierDecayAlt.P.FormNormSumIdentities.GlobalTheory
open Formalism.FourierDecayAlt.P.PBJ

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.GlobalTheory.kapB_mul (n : ℕ) :
    kapB n * ((Real.toNNReal (‖U.betaU‖ / (2 * Real.pi)) ^ (Fintype.card (Fin (n + 1)) +
        (Fintype.card (G.UT (n + 1)) + Fintype.card (Fin (n + 1)))) : NNReal) : ℝ) = 1 := by sorry
