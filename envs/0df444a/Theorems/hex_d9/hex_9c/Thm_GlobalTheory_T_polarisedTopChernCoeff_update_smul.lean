-- Prove2me | Theorems.hex_d9.hex_9c.Thm_GlobalTheory_T_polarisedTopChernCoeff_update_smul
-- name    : GlobalTheory.T.polarisedTopChernCoeff_update_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:08:43.460481+00:00
-- url     : https://prove2.me/theorems/d99ce0c8-9b1c-57b7-9120-98d1e9fff6b8
-- title:
--   T: polarised Top Chern Coeff update smul
-- statement:
--   The T construction uses the polarised Top Chern Coeff update smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffUpdateSmulStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffUpdateSmulStatement.lean#L8-L9

import Mathlib
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateSmul
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_d4.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polarisedTopChernCoeff_update_smul : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (K : Fin n → EndValuedForm11Coeffs n r) (j : Fin n) (t : ℂ) (L : EndValuedForm11Coeffs n r), mixTop (Function.update K j (t • L)) = t * mixTop (Function.update K j L) := by sorry
