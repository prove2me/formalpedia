-- Prove2me | Theorems.hex_b2.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HilbertSchmidtFunctionals_sigmaFinite_of_haar_on
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals.sigmaFinite_of_haar_on
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:50:07.81416+00:00
-- url     : https://prove2.me/theorems/b2af7c65-5bb3-50a8-9328-03bc59eda165
-- title:
--   Hilbert Schmidt Functionals: sigma Finite of haar on
-- statement:
--   The Hilbert Schmidt Functionals construction uses the sigma Finite of haar on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HilbertSchmidtContinuousFunctional.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HilbertSchmidtContinuousFunctional.lean#L93-L95

import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_37.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HilbertSchmidtContinuousFunctional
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals.sigmaFinite_of_haar_on {U : Set (Mat k r)} {μ : Measure (Mt k r)} (h : IsHaarOn U μ) : SigmaFinite μ := by sorry
