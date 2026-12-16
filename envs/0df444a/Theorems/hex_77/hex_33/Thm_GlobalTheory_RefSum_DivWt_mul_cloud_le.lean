-- Prove2me | Theorems.hex_77.hex_33.Thm_GlobalTheory_RefSum_DivWt_mul_cloud_le
-- name    : GlobalTheory.RefSum.DivWt.mul_cloud_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:56:23.207488+00:00
-- url     : https://prove2.me/theorems/773364c7-2c85-5857-aa24-5573605c5dc0
-- title:
--   Div Wt: mul cloud le
-- statement:
--   The Div Wt construction uses the mul cloud le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPointOfSize.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPointOfSize.lean#L38-L50

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_7d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHoldsStatement
import Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
import Definitions.hex_37.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightGapsBlockAndBar
import Definitions.hex_0d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPointOfSize
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FactorDepth GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.MeanTop
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.DivWt
variable {ι : Type} [Fintype ι] {N : ℕ} (W : Wts ι N) (h : W.Hyp) (hd : W.IsDiv)
include h hd
omit [Fintype ι]

theorem GlobalTheory.RefSum.DivWt.mul_cloud_le (τ : ι) (a : Fin N) (ha : (a : ℕ) < W.kc) : (W.T : ℝ) * (W.u1 τ a : ℝ) ≤ W.S + 2 * N := by sorry
