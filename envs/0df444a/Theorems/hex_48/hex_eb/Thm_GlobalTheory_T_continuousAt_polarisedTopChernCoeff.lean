-- Prove2me | Theorems.hex_48.hex_eb.Thm_GlobalTheory_T_continuousAt_polarisedTopChernCoeff
-- name    : GlobalTheory.T.continuousAt_polarisedTopChernCoeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:07:00.769481+00:00
-- url     : https://prove2.me/theorems/48ebb818-3a06-57aa-a8bd-d675a87b2137
-- title:
--   T: continuous At polarised Top Chern Coeff
-- statement:
--   The T construction uses the continuous At polarised Top Chern Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtPolarisedTopChernCoeffStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtPolarisedTopChernCoeffStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPolarisedTopChernCoeff
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_bc.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPolarisedTopChernCoeffStatement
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

theorem GlobalTheory.T.continuousAt_polarisedTopChernCoeff : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] {K : V n → Fin n → EndValuedForm11Coeffs n r} {v : V n}, (∀ i a b p q, ContinuousAt (fun x => K x i a b p q) v) → ContinuousAt (fun x => mixTop (K x)) v := by sorry
