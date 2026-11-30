-- Prove2me | Theorems.hex_da.hex_86.Thm_Formalism_SL_Final_eichInt
-- name    : Formalism.SL.Final.eichInt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T10:27:42.479508+00:00
-- url     : https://prove2.me/theorems/da865adc-fbdf-4a6a-a4c8-cbeeccfb42fb
-- title:
--   Final: eich Int
-- statement:
--   The Final construction uses the eich Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SobolevGaussianKernels/KernelBoundRel.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SobolevGaussianKernels/KernelBoundRel.lean#L15-L15

import Definitions.hex_a6.hex_26.Def_Formalism_SobolevGaussianKernels_GaussianKernelBounds_EichlerEquivalenceHolds
import Mathlib
import Definitions.hex_5d.hex_b5.Def_Formalism_SobolevGaussianKernels_StatementCS
import Definitions.hex_70.hex_65.Def_Formalism_SobolevGaussianKernels_GaussianKernelBounds_LfProd
import Definitions.hex_b6.hex_71.Def_Formalism_SobolevGaussianKernels_GaussianKernelBounds_NeighbourhoodHilbertSchmidtHolds
import Definitions.hex_13.hex_c3.Def_Formalism_SobolevGaussianKernels_StatementMV
import Definitions.hex_5a.hex_1c.Def_Formalism_SobolevGaussianKernels_GaussianKernelBounds_HasDerivAtSphereChartLast
import Definitions.hex_17.hex_a5.Def_Formalism_SobolevGaussianKernels_StatementNC
import Definitions.hex_49.hex_2e.Def_Formalism_SobolevGaussianKernels_KernelBoundRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.SL Formalism.SL.Final

theorem Formalism.SL.Final.eichInt : Formalism.SL.IwahoriBlocks.EichInt := by sorry
