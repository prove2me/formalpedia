-- Prove2me | Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_dot_unit
-- name    : ReciprocityTheory.ChartRestriction.DS.Xi.StepA.ea_dot_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T09:52:13.595921+00:00
-- url     : https://prove2.me/theorems/cbe4877a-fc14-5491-bee8-7841db5c5851
-- title:
--   Step A: ea dot unit
-- statement:
--   The Step A construction uses the ea dot unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/LastBasisZero.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/LastBasisZero.lean#L52-L54

import Definitions.hex_0c.hex_f4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_Phi2
import Definitions.hex_a6.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_LastBasisZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.StepA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Xi.StepA.ea_dot_unit {k r : ℕ} {κ : Mat k r} (h : κᴴ * κ = 1) (v w : Fin (2 * r + k + 1) → ℂ) :
    star (κ *ᵥ v) ⬝ᵥ (κ *ᵥ w) = star v ⬝ᵥ w := by sorry
