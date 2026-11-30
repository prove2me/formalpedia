-- Prove2me | Theorems.hex_d3.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_lintegral_S_pow_AB
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.bc_lintegral_S_pow_AB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:05:04.85323+00:00
-- url     : https://prove2.me/theorems/d3476831-1a78-57e4-b9a5-a47e853724a9
-- title:
--   Mult1: bc lintegral S pow AB
-- statement:
--   The Mult1 construction uses the bc lintegral S pow AB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConvA.lean#L137-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConvA.lean#L137-L244

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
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
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.bc_lintegral_S_pow_AB (hM : UnitaryGroupStructuralFacts) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : RealPlaceData k r Wp Wq) (hW : D.μW' = D.μW) :
    (∫⁻ p : Mt k r × Mt k r, bcPow (AB k r) (mulM (p.2, p.1)) ∂(D.μW.prod D.μN)) < ∞ := by sorry
