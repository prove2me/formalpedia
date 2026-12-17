-- Prove2me | Theorems.hex_65.hex_fb.Thm_GlobalTheory_CovHt_BudgetPf_l1_u_le
-- name    : GlobalTheory.CovHt.BudgetPf.l1_u_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:53:48.624728+00:00
-- url     : https://prove2.me/theorems/65fb9411-9713-51c7-beaf-34db27030dd2
-- title:
--   Budget Pf: l1 u le
-- statement:
--   The Budget Pf construction uses the l1 u le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BudgetOfSizeAndWeight.lean#L109-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BudgetOfSizeAndWeight.lean#L109-L127

import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivPredLeReal
import Definitions.hex_4a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1Bound
import Definitions.hex_1d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDividedSlopeWeightsBaseHeight
import Definitions.hex_66.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadLeAt
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatMulLogLeLog
import Definitions.hex_98.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDivPredMemOfPrime
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BudgetOfSizeAndWeight
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.BudgetPf

theorem GlobalTheory.CovHt.BudgetPf.l1_u_le {ι : Type} [Fintype ι] {N : ℕ} (W : GlobalTheory.MeanTop.Wts ι N) (hW : W.Hyp) (hS : 0 ≤ W.S) :
    GlobalTheory.MeanTop.l1 W.u ≤ Fintype.card ι * (N * W.S + ((N - W.kc : ℕ) : ℝ) * (2 * W.b)) := by sorry
