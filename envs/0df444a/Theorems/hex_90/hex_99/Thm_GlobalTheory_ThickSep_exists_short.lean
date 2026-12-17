-- Prove2me | Theorems.hex_90.hex_99.Thm_GlobalTheory_ThickSep_exists_short
-- name    : GlobalTheory.ThickSep.exists_short
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:10:30.054666+00:00
-- url     : https://prove2.me/theorems/9099406a-91cf-5d1f-a712-fe444cfe258b
-- title:
--   Thick Sep: exists short
-- statement:
--   The Thick Sep construction uses the exists short property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeepCongruenceElementSeparatesChartBallThickFram.lean#L58-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeepCongruenceElementSeparatesChartBallThickFram.lean#L58-L139

import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsTauZeroNonzeroAll
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_73.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantChartPointCentreFactorTwo
import Definitions.hex_f4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardGroupElementsChartReturnLe
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_3e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepCongruenceElementSeparatesChartBallThickFram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
noncomputable section
open GlobalTheory GlobalTheory.ThickSep
open ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates Module Submodule
open scoped ComplexConjugate Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ThickSep.exists_short (X : Data E r) (x : Frame X.Ψ r) (hx : x ∈ X.dom)
    (hsd : EqCovol.IsSelfDualTr X) (hl : 0 < X.firstMinimumSq x) :
    ∃ v : Fin (2 * fdeg E * r) → Fin r → E, (∀ i, v i ∈ X.Λ) ∧ LinearIndependent ℚ v ∧
      ∃ φ : (Fin r → E) →+ EuclideanSpace ℝ (Fin (2 * fdeg E * r)),
        (∀ u, ‖φ u‖ ^ 2 = Qf X x u) ∧
        ∀ i, ‖φ (v i)‖ ^ 2 ≤ (((2 * fdeg E * r : ℕ) : ℝ) ^ 2 / √(X.firstMinimumSq x)) ^ 2 := by sorry
