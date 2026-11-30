-- Prove2me | Theorems.hex_5b.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_fct_char
-- name    : ReciprocityTheory.ChartRestriction.DS.fct_char
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:55:37.39719+00:00
-- url     : https://prove2.me/theorems/5b2bcc79-cbff-5543-ad45-f26e9da57a2d
-- title:
--   DS: fct char
-- statement:
--   The DS construction uses the fct char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L89-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L89-L123

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}

theorem ReciprocityTheory.ChartRestriction.DS.fct_char (T : S7.KType ε Λ) (b c : T.V) :
    ((Module.finrank ℂ T.V : ℂ) / ((S7.muK ε Set.univ).toReal : ℂ)) *
        ∫ k, star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) * ⟪b, T.op k c⟫_ℂ ∂(S7.muK ε) =
      ⟪b, c⟫_ℂ := by sorry
