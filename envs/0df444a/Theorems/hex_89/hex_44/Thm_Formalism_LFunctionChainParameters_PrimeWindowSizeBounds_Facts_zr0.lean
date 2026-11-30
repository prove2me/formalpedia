-- Prove2me | Theorems.hex_89.hex_44.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_zr0
-- name    : Formalism.LFunctionChainParameters.PrimeWindowSizeBounds.Facts.zr0
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:02:28.201339+00:00
-- url     : https://prove2.me/theorems/8944cd37-3c08-4fa4-bfb6-a6e435723910
-- title:
--   Facts: zr0
-- statement:
--   The Facts construction uses the zr0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/OneLeThresholdMulPowers.lean#L269-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/OneLeThresholdMulPowers.lean#L269-L272

import Definitions.hex_8c.hex_51.Def_Formalism_SizeWindowBrackets_WindowSettingSatisfiable
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
open Finset Classical
open Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.LErr
open Formalism.LFunctionChainParameters.PrimeWindowSizeBounds.Facts
variable {P : Par} {e K z u E X S sb v w8 : ℝ} (F : Facts P e K z u E X S sb v w8)
include F

theorem Formalism.LFunctionChainParameters.PrimeWindowSizeBounds.Facts.zr0 (i : ℕ) : 0 ≤ 100 * z ^ i * P.x⁻¹ := by sorry
