-- Prove2me | Theorems.hex_9b.hex_8a.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_UN__f15f3b1fe054
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_UN__f15f3b1fe054
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:55.747031+00:00
-- url     : https://prove2.me/theorems/9b8a6e1f-c330-5673-a315-a806523d4067
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 Top H ae UN  f15f3b1fe054: P2 M Reciprocity Theory Chart Restriction DS Mult1 Top H ae UN  f15f3b1fe054
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 Top H ae UN  f15f3b1fe054 construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 Top H ae UN  f15f3b1fe054 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HalfRatioLeSegmentBaseOfStd.lean#L155-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HalfRatioLeSegmentBaseOfStd.lean#L155-L163

import Definitions.hex_db.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MinorsOnOfDD
import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_UN__f15f3b1fe054 (D : RealPlaceData k r Wp Wp) :
    ∀ᵐ p ∂(D.μW'.prod D.μN), Matrix.of p.1 ∈ UWset k r D.z' ∧ Matrix.of p.2 ∈ Nset k r := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«TopH».«ae_UN'» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_UN__f15f3b1fe054
