-- Prove2me | Theorems.hex_80.hex_25.Thm_GlobalTheory_GoodTop_sum_mixTop_position_sub
-- name    : GlobalTheory.GoodTop.sum_mixTop_position_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:16.791114+00:00
-- url     : https://prove2.me/theorems/8025ed3a-8abc-53aa-8a91-b91b692743cc
-- title:
--   Good Top: sum mix Top position sub
-- statement:
--   The Good Top construction uses the sum mix Top position sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPolarisedTopChernCoeffTransgressionTelescope.lean#L10-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPolarisedTopChernCoeffTransgressionTelescope.lean#L10-L51

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_19.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffSlotLinearStatement
import Definitions.hex_50.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPolarisedTopChernCoeffTransgressionTelescope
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
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.sum_mixTop_position_sub {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (K₁ K₀ : EndValuedForm11Coeffs n r) :
    ∑ j : Fin n, mixTop (intersection_update_fsHerm_neg_one K₁ (K₁ - K₀) K₀ j) = mixTop (fun _ => K₁) - mixTop fun _ => K₀ := by sorry
