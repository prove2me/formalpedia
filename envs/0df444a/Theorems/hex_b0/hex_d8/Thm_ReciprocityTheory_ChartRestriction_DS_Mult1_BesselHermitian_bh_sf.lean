-- Prove2me | Theorems.hex_b0.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_bh_sf
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian.bh_sf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:24:04.348881+00:00
-- url     : https://prove2.me/theorems/b0d8197a-2db3-5d0c-8911-65983e8ab874
-- title:
--   Bessel Hermitian: bh sf
-- statement:
--   The Bessel Hermitian construction uses the bh sf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeHerm.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeHerm.lean#L22-L24

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ab.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeHerm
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian.bh_sf {U : Set (Mat k r)} {μ : Measure (Mt k r)} (h : IsHaarOn U μ) : SigmaFinite μ := by sorry
