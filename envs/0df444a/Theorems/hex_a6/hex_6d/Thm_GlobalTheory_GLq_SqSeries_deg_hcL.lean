-- Prove2me | Theorems.hex_a6.hex_6d.Thm_GlobalTheory_GLq_SqSeries_deg_hcL
-- name    : GlobalTheory.GLq.SqSeries.deg_hcL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:53:56.442615+00:00
-- url     : https://prove2.me/theorems/a66dee10-6270-5d11-b9fe-af7da0a663c2
-- title:
--   Sq Series: deg hc L
-- statement:
--   The Sq Series construction uses the deg hc L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGenericSeriesSquarefreeLabels.lean#L81-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGenericSeriesSquarefreeLabels.lean#L81-L103

import Mathlib
import Definitions.hex_98.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentProperties
import Definitions.hex_36.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharIdemOfIsSeries
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
import Definitions.hex_2b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListDegreeStatement
import Definitions.hex_f2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMulStatement
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOneStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_dd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenericSeriesSquarefreeLabels
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.BadShare GlobalTheory.BadShare.Basic
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.SqSeries
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.SqSeries.deg_hcL (L : List (Pc g)) (n : ℕ) (hn : n = degL L)
    (h : ∀ p ∈ L, 0 < p.1 ∧ p.2 1 = ∏ i ∈ Finset.Ico 1 p.1, ((g : ℂ) ^ i - 1)) :
    hcL L n 1 * (L.map fun p => ((g : ℂ) ^ p.1 - 1)).prod = ∏ i ∈ Finset.range n, ((g : ℂ) ^ (i + 1) - 1) := by sorry
