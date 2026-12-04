-- Prove2me | Theorems.hex_77.hex_f1.Thm_P2M_Formalism_FourierDecayAlt_P_CutBP_cv_smul__335b4b985caf
-- name    : P2M_Formalism_FourierDecayAlt_P_CutBP_cv_smul__335b4b985caf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:45:13.999917+00:00
-- url     : https://prove2.me/theorems/77f19173-045e-5871-85b2-fdb79a95400d
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut BP cv smul  335b4b985caf: P2 M Formalism Fourier Decay Alt P Cut BP cv smul  335b4b985caf
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut BP cv smul  335b4b985caf construction uses the P2 M Formalism Fourier Decay Alt P Cut BP cv smul  335b4b985caf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolPair.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolPair.lean#L22-L24

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
import Definitions.hex_60.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyReal
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
import Definitions.hex_ad.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_Formalism_FourierDecayAlt_P_CutBP_cv_smul__335b4b985caf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Y α : ℂ) (f : B.Mat k r → E) :
    Q.CV k r Y (α • f) = α • Q.CV k r Y f := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutBP».«cv_smul'» := P2M_Formalism_FourierDecayAlt_P_CutBP_cv_smul__335b4b985caf
