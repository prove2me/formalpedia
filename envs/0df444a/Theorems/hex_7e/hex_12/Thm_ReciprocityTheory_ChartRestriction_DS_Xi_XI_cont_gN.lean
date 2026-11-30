-- Prove2me | Theorems.hex_7e.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_XI_cont_gN
-- name    : ReciprocityTheory.ChartRestriction.DS.Xi.XI.cont_gN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T09:49:59.275906+00:00
-- url     : https://prove2.me/theorems/7e121139-a342-4f23-a81b-827735157c4b
-- title:
--   XI: cont g N
-- statement:
--   The XI construction uses the cont g N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/GaNonneg.lean#L151-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/GaNonneg.lean#L151-L155

import Definitions.hex_87.hex_04.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_GramReDetLe
import Definitions.hex_91.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_GaNonneg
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
open scoped ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.XI
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Xi.GS ReciprocityTheory.ChartRestriction.DS.Xi.GSB

theorem ReciprocityTheory.ChartRestriction.DS.Xi.XI.cont_gN {k r : ℕ} : Continuous (gN : Mat k r → ℝ) := by sorry
