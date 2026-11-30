-- Prove2me | Theorems.hex_b8.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_inv_inv_G
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.inv_inv_G
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:50:27.615944+00:00
-- url     : https://prove2.me/theorems/b86f44fe-3d06-551c-a275-f2dc40f29208
-- title:
--   Reproducing Formula: inv inv G
-- statement:
--   The Reproducing Formula construction uses the inv inv G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L114-L115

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.inv_inv_G {k r : ℕ} (hCG : IsClosedSubgroup (GV k r)) {g : Mat k r} (hg : g ∈ GV k r) :
    g⁻¹⁻¹ = g := by sorry
