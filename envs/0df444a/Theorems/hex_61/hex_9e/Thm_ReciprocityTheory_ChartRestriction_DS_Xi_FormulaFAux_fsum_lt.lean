-- Prove2me | Theorems.hex_61.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_fsum_lt
-- name    : ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.fsum_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T15:56:24.61088+00:00
-- url     : https://prove2.me/theorems/619e3fea-6975-4ba4-b746-4a49e570035b
-- title:
--   Formula FAux: fsum lt
-- statement:
--   The Formula FAux construction uses the fsum lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/DelFormula.lean#L279-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/DelFormula.lean#L279-L290

import Definitions.hex_55.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HeisenbergDualBaseVectorFormula
import Definitions.hex_51.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_DelFormula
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
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux

theorem ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.fsum_lt (r' m : ℕ) (hm : m ≤ r' + 1) (g : ℕ → ℂ) :
    ∑ j : Fin (1 + r'), (if j.val < m then g j.val else 0) = ∑ j ∈ Finset.range m, g j := by sorry
