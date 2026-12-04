-- Prove2me | Theorems.hex_91.hex_9a.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_slice_eq
-- name    : Formalism.FourierDecayAlt.P.SliceIntegralLemmas.slice_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:06:46.146487+00:00
-- url     : https://prove2.me/theorems/919a7d18-b40b-53e3-8ffc-3a9ded82a502
-- title:
--   Slice Integral Lemmas: slice eq
-- statement:
--   The Slice Integral Lemmas construction uses the slice eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ProperLeftVariablesDomain.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ProperLeftVariablesDomain.lean#L67-L75

import Definitions.hex_84.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceIntegralJacobianFactor
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_df.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowVLift
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_04.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastMCastM
import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
import Definitions.hex_f3.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VLetZeroNear
import Definitions.hex_54.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniOfCore
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_ad.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperLeftVariablesDomain
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LeftFubiniLemmas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.SliceIntegralLemmas.slice_eq {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ) (H : B.Mat k r → E) (a : C.LPt) (hle : D.ptSize a ≤ r)
    (h2 : r - D.ptSize a = r - D.ptSize a) (e : D.ptSize a + (r - D.ptSize a) = r) :
    D.castF h2 (D.sliceAt k r z z' H a) =
      U.PhiFun (s := 0) k (r - D.ptSize a) (D.ptPerm a) (D.ptDiag a) (D.castV e.symm z) (D.castV e.symm z')
        (D.castF e H) (fun a => a.elim0) := by sorry
