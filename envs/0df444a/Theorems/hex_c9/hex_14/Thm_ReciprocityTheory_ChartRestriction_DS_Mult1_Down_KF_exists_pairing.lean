-- Prove2me | Theorems.hex_c9.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Down_KF_exists_pairing
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF.exists_pairing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:44:08.870855+00:00
-- url     : https://prove2.me/theorems/c9143079-7007-4dff-be76-457faf5650ef
-- title:
--   KF: exists pairing
-- statement:
--   The KF construction uses the exists pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JKFinA.lean#L41-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JKFinA.lean#L41-L77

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
variable {K : Type} [Group K] [TopologicalSpace K]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF.exists_pairing [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hsep : (finAlg K).SeparatesPoints) (g : C(K, ℂ)) (hg : g 1 ≠ 0) :
    ∃ α : C(K, ℂ), Fin2 α ∧ ∫ κ, α κ * g κ ∂μ ≠ 0 := by sorry
