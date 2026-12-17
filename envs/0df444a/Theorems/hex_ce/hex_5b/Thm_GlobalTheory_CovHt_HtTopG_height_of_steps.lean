-- Prove2me | Theorems.hex_ce.hex_5b.Thm_GlobalTheory_CovHt_HtTopG_height_of_steps
-- name    : GlobalTheory.CovHt.HtTopG.height_of_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:58:29.19375+00:00
-- url     : https://prove2.me/theorems/ce5b50c3-b36d-511f-a224-2df446a1ed41
-- title:
--   Ht Top G: height of steps
-- statement:
--   The Ht Top G construction uses the height of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/TwoLtHalfFinrank.lean#L126-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/TwoLtHalfFinrank.lean#L126-L145

import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbsEntrySumNonneg
import Definitions.hex_18.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAbsExOfLe
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageHeightAddLogNonneg
import Definitions.hex_b1.hex_00.Def_Development_WeilBound_CoreStatements_NefModelVolumes_VolLLe
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_42.hex_36.Def_Development_WeilBound_CoreStatements_NefModelVolumes_TwoLtHalfFinrank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.HtTopG

theorem GlobalTheory.CovHt.HtTopG.height_of_steps : SelfIntersectionVolumeEstimates.VolInputs → Hypotheses2 → DeepGood → Size → Deg → Short → Geom → MultC → Budget →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (T : CoreJ D), LawsJ T → D.R.m ^ 2 ≤ D.R.k → ∀ j : ℕ, 1 ≤ j → j < D.R.m → ∀ (Y : Deep T.toCore j) (e : ℕ) (o : ℝ), Y.Good e o → Y.d.l₂.M'.primeFactors.card ≤ 15 → MeanAll Y.U (xiR D) (ell D) C) →
    Height := by sorry
