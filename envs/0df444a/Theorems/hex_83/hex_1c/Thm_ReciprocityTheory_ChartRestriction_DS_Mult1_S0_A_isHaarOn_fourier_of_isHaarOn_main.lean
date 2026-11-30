-- Prove2me | Theorems.hex_83.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_isHaarOn_fourier_of_isHaarOn_main
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.isHaarOn_fourier_of_isHaarOn_main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:00:45.932118+00:00
-- url     : https://prove2.me/theorems/831cced7-5bfe-5a18-94b8-795fd0b5022a
-- title:
--   A: is Haar On fourier of is Haar On main
-- statement:
--   The A construction uses the is Haar On fourier of is Haar On main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/HaarUp.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/HaarUp.lean#L28-L32

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp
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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.isHaarOn_fourier_of_isHaarOn_main (hSF : HaarUniqueSF) (hCW : ClosedW) (hHW : HaarWExists) {k r : ℕ}
    {z : Fin (2 * r + k + 1) → ℂ} {μW : Measure (Mt k r)} (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hμ : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW) : Formalism.FourierDecayAlt.B.IsHaarOn (UWset k r z) μW := by sorry
