-- Prove2me | Theorems.hex_5f.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_beOp_left
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.beOp_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:42:59.510231+00:00
-- url     : https://prove2.me/theorems/5f7b6c07-2cba-543f-8cc7-327ba1d91206
-- title:
--   Be Equiv: be Op left
-- statement:
--   The Be Equiv construction uses the be Op left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L210-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L210-L258

import Definitions.hex_c0.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivA
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.beOp_left (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hF : BEFacts D) (u u' : X.Hs)
    (hI : Integrable (beInt D X u u') (D.μW.prod D.μN)) {h0 m : Mat k r} (hh0 : h0 ∈ UWset k r D.z)
    (hm : m ∈ Nset k r) :
    beOp D X (X.σ (m * h0) u) u' = psiD D m • (D.π h0).comp (beOp D X u u') := by sorry
