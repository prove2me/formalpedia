-- Prove2me | Theorems.hex_57.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_psiD_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.psiD_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:58:55.244305+00:00
-- url     : https://prove2.me/theorems/571ad2b3-aa5f-52db-a724-d1f1c8fbb888
-- title:
--   Be Equiv: psi D inv
-- statement:
--   The Be Equiv construction uses the psi D inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L80-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean#L80-L93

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.psiD_inv (D : RealPlaceData k r Wp Wp) (hF : BEFacts D) {m : Mat k r} (hm : m ∈ Nset k r) :
    psiD D m⁻¹ = star (psiD D m) := by sorry
