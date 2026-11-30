-- Prove2me | Theorems.hex_77.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_mc_sig_left
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.mc_sig_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:25:46.062092+00:00
-- url     : https://prove2.me/theorems/778b02b8-ad31-58a2-9b26-967d9cf84446
-- title:
--   Be Equiv: mc sig left
-- statement:
--   The Be Equiv construction uses the mc sig left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L14-L17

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
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.mc_sig_left (X : SigData k r) (u u' : X.Hs) {a b : Mat k r} (ha : a ∈ GV k r) (hb : b ∈ GV k r) :
    mc X (X.σ b u) u' a = mc X u u' (a * b) := by sorry
