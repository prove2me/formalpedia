-- Prove2me | Theorems.hex_d3.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beInt_integrable_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.beInt_integrable_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:28:55.990267+00:00
-- url     : https://prove2.me/theorems/d3837b43-94ff-4c9b-8488-68175f793718
-- title:
--   Top H: be Int integrable of
-- statement:
--   The Top H construction uses the be Int integrable of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BeIntIntegrableOf.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BeIntIntegrableOf.lean#L27-L40

import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Definitions.hex_a2.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntIntegrableOf
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.beInt_integrable_of (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D) (hX : SqIntG D X)
    (ha : aM k r ≤ X.a) (h0 : StSchurG) (h1 : StPairs) (h1' : StBeConv) :
    ∀ u ∈ Vfl X, ∀ u' ∈ Vfl X, Integrable (beInt D X u u') (D.μW.prod D.μN) := by sorry
