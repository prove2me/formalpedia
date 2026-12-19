-- Prove2me | Theorems.hex_49.hex_e9.Thm_GlobalTheory_HilbertThetaSeries_EvenLat_Cpos
-- name    : GlobalTheory.HilbertThetaSeries.EvenLat.Cpos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:46:23.124278+00:00
-- url     : https://prove2.me/theorems/49e94037-744e-576a-b23e-f2343f1bb542
-- title:
--   Even Lat: Cpos
-- statement:
--   The Even Lat construction uses the Cpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsEvenPositiveDefiniteIntMatrixDetSq.lean#L34-L39

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_9f.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.EvenLat

theorem GlobalTheory.HilbertThetaSeries.EvenLat.Cpos (n : ℕ) : (Cm ℝ n).PosDef := by sorry
