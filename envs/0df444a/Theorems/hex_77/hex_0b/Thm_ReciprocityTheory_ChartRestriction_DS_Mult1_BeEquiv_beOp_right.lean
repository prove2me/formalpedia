-- Prove2me | Theorems.hex_77.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_beOp_right
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.beOp_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:15.166375+00:00
-- url     : https://prove2.me/theorems/770b3373-b03e-5bb3-8f7d-e3636f78f9a1
-- title:
--   Be Equiv: be Op right
-- statement:
--   The Be Equiv construction uses the be Op right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L260-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L260-L315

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.beOp_right (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hF : BEFacts D) (u u' : X.Hs)
    (hI : Integrable (beInt D X u u') (D.μW.prod D.μN)) {h0 m : Mat k r} (hh0 : h0 ∈ UWset k r D.z)
    (hm : m ∈ Nset k r) :
    beOp D X u (X.σ (m * h0) u') = star (psiD D m) • (beOp D X u u').comp (D.π h0⁻¹) := by sorry
