-- Prove2me | Theorems.hex_70.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_key_bound
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.key_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:50:33.115129+00:00
-- url     : https://prove2.me/theorems/70fa906d-5047-527f-94f7-c364b5c1333f
-- title:
--   Reproducing Formula: key bound
-- statement:
--   The Reproducing Formula construction uses the key bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L131-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L131-L152

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.key_bound {A B X K a : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hX : 1 ≤ X) (hK : 0 < K) (ha : 0 ≤ a)
    (h : X ≤ K * (A * B)) :
    A ^ (-a) * B ^ (-a) ≤ K ^ (a / 2) * (A ^ (-(a / 2)) * X ^ (-(a / 2))) := by sorry
