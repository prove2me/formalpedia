-- Prove2me | Theorems.hex_cb.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_Iv_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.Iv_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:36:21.508323+00:00
-- url     : https://prove2.me/theorems/cbdd723e-c3c3-583c-9d59-73ac36488242
-- title:
--   Bessel Positivity: Iv mem
-- statement:
--   The Bessel Positivity construction uses the Iv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosA.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosA.lean#L96-L103

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.Iv_mem {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hCW : ClosedW) (hCN : ClosedN) (hUN : UWNormal)
    {p : Mt k r × Mt k r} (hp : p ∈ SS z) : Iv p ∈ SS z := by sorry
