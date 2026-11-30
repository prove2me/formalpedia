-- Prove2me | Theorems.hex_9c.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ig_psiGen_continuous
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.ig_psiGen_continuous
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:50:27.754422+00:00
-- url     : https://prove2.me/theorems/9c000785-04a0-58e0-b744-05a39d1a84ae
-- title:
--   A: ig psi Gen continuous
-- statement:
--   The A construction uses the ig psi Gen continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/IntegrandA.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/IntegrandA.lean#L36-L41

import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_PsiGen
import Definitions.hex_34.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_IntegrandA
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
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.ig_psiGen_continuous (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) :
    Continuous (Formalism.MainNotions.S.psiGen k r z c) := by sorry
