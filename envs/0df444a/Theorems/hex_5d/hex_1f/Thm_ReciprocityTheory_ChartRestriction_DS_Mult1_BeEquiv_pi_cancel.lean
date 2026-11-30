-- Prove2me | Theorems.hex_5d.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_pi_cancel
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.pi_cancel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:58:53.712953+00:00
-- url     : https://prove2.me/theorems/5d1ffa0f-c68a-59ab-9702-ebb86bd4dd13
-- title:
--   Be Equiv: pi cancel
-- statement:
--   The Be Equiv construction uses the pi cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L197-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L197-L208

import Definitions.hex_c0.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivA
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.pi_cancel (D : RealPlaceData k r Wp Wp) {h0 : Mat k r} (hh0 : h0 ∈ UWset k r D.z) (w : Wp) :
    D.π h0 (D.π h0⁻¹ w) = w := by sorry
