-- Prove2me | Theorems.hex_a2.hex_73.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_herm_bvec_esI__4a59eeeb9619
-- name    : P2M_Formalism_FourierDecayAlt_P_PBM_herm_bvec_esI__4a59eeeb9619
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:17:52.233524+00:00
-- url     : https://prove2.me/theorems/a273dd73-ceb4-5aa2-b4b8-a43ae56e5dbd
-- title:
--   P2 M Formalism Fourier Decay Alt P PBM herm bvec es I  4a59eeeb9619: P2 M Formalism Fourier Decay Alt P PBM herm bvec es I  4a59eeeb9619
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBM herm bvec es I  4a59eeeb9619 construction uses the P2 M Formalism Fourier Decay Alt P PBM herm bvec es I  4a59eeeb9619 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L76-L80

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_PBM_herm_bvec_esI__4a59eeeb9619 {r : ℕ} (v : Fin (2 * r + k + 1) → ℂ) (b : Fin r) :
    herm (Hpk k r) v (bvec (esI k r b)) = v (eI k r b) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBM».«herm_bvec_esI'» := P2M_Formalism_FourierDecayAlt_P_PBM_herm_bvec_esI__4a59eeeb9619
