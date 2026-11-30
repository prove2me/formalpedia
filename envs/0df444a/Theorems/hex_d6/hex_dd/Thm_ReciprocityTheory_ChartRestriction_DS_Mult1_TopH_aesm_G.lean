-- Prove2me | Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_aesm_G
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.aesm_G
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:26:36.062876+00:00
-- url     : https://prove2.me/theorems/d6ddb7cc-2b17-51e2-a456-68d4c8b57c8c
-- title:
--   Top H: aesm G
-- statement:
--   The Top H construction uses the aesm G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L35-L39

import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.aesm_G {E : Type} [NormedAddCommGroup E] (D : RealPlaceData k r Wp Wp) {f : Mt k r → E}
    (hf : ContinuousOn f (GV k r : Set (Mt k r))) : AEStronglyMeasurable f D.μG := by sorry
