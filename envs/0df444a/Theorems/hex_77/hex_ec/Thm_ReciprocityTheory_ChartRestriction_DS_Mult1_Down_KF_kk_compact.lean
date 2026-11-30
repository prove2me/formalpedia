-- Prove2me | Theorems.hex_77.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Down_KF_kk_compact
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF.kk_compact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:36:50.343878+00:00
-- url     : https://prove2.me/theorems/77ecadde-339d-546b-a109-4a1248807f31
-- title:
--   KF: kk compact
-- statement:
--   The KF construction uses the kk compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JKFinA.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JKFinA.lean#L108-L113

import Definitions.hex_f9.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_BesselIsometryScalar
import Definitions.hex_e2.hex_5d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_LocalSquareIntegrableKFinite
import Definitions.hex_be.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA
import Definitions.hex_45.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JKFinA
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Down ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF
open ReciprocityTheory.ChartRestriction.DS.Mult1 Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF.kk_compact (h : UnitaryGroupStructuralFacts) : IsCompact {x : Mt k r | (Matrix.of x : Mat k r) ∈ KK k r} := by sorry
