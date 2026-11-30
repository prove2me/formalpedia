-- Prove2me | Theorems.hex_5e.hex_97.Thm_Formalism_FourierDecayAlt_P_A5x5_isUnit_prod
-- name    : Formalism.FourierDecayAlt.P.A5x5.isUnit_prod
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:27:07.423784+00:00
-- url     : https://prove2.me/theorems/5e97e1a0-ec0f-4135-bd01-e23f75275ed4
-- title:
--   A5x5: is Unit prod
-- statement:
--   The A5x5 construction uses the is Unit prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/KernelNonzeroModulusDeterminantEq.lean#L851-L853
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/KernelNonzeroModulusDeterminantEq.lean#L851-L853

import Definitions.hex_ab.hex_83.Def_Formalism_HermitianCurvature_BlockKernelPropertiesOfSteps
import Definitions.hex_82.hex_b1.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LowUniMulVecELast
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.A5x5
variable {K : Type} [CommRing K] {R : Subring K}

theorem Formalism.FourierDecayAlt.P.A5x5.isUnit_prod {n : ℕ} (f : Fin n → Kˣ) : IsUnit (∏ a : Fin n, ((f a : Kˣ) : K)) := by sorry
