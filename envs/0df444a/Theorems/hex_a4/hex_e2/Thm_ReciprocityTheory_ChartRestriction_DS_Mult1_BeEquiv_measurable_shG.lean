-- Prove2me | Theorems.hex_a4.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_measurable_shG
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.measurable_shG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:18.802837+00:00
-- url     : https://prove2.me/theorems/a4e24206-e188-5c29-9727-d1b0139c2179
-- title:
--   Be Equiv: measurable sh G
-- statement:
--   The Be Equiv construction uses the measurable sh G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L102-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L102-L119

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.measurable_shG (m : Mat k r) : Measurable (Function.uncurry (shG (k := k) (r := r) m)) := by sorry
