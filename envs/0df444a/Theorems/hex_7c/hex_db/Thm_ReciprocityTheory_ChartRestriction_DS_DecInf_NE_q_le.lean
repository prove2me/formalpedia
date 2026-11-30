-- Prove2me | Theorems.hex_7c.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_q_le
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.NE_q_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T17:03:11.321776+00:00
-- url     : https://prove2.me/theorems/7cdb5cd7-ee05-5d2a-ba10-eefc2a515f6f
-- title:
--   Dec Inf: NE q le
-- statement:
--   The Dec Inf construction uses the NE q le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L183-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L183-L256

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_79.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FormBSelfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.NE_q_le {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {D' : Submodule ℂ H'}
    (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ D) (E' : Fin n → Fin n → Module.End ℂ D')
    (S : Submodule ℂ (Fin n → D)) (hS : ∀ a b, ∀ f ∈ S, tensV E a b f ∈ S)
    (q : (Fin n → D) → D') (P : Module.End ℂ (Fin n → D)) (d : ℕ)
    (hP : ∀ j, ∃ C : ℝ, ∀ f ∈ S, NT E j (P f) ≤ C * NT E (j + d) f)
    (ka : ℝ) (hka : ka ≠ 0)
    (hT2 : ∀ a b, ∀ f ∈ S, q (tensV E a b f) = E' a b (q f))
    (hT3 : ∀ f ∈ S, ((ka * ‖((q f : D') : H')‖ ^ 2 : ℝ) : ℂ) = formB ε (P f) (P f)) (j : ℕ) :
    ∃ C : ℝ, ∀ f ∈ S, NE E' j (q f) ≤ C * NT E (j + d) f := by sorry
