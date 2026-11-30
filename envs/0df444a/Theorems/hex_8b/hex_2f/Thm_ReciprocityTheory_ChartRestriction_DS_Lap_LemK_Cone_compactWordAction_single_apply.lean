-- Prove2me | Theorems.hex_8b.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_compactWordAction_single_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.compactWordAction_single_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:09:17.308747+00:00
-- url     : https://prove2.me/theorems/8b2ff616-21c3-5dea-b73a-f8d356f2153e
-- title:
--   Cone: compact Word Action single apply
-- statement:
--   The Cone construction uses the compact Word Action single apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/InnerCompactWordActionAdjoint.lean#L120-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/InnerCompactWordActionAdjoint.lean#L120-L133

import Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_4f.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_InnerCompactWordActionAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.compactWordAction_single_apply (hV : IsKStableSub ε E V) {a b : Fin n} (hab : ε a = ε b)
    (p q : List (Fin n × Fin n) × Fin n) (v : V) :
    compactWordAction ε E V hV a b (Finsupp.single p v) q = (if p.2 = q.2 then adLW a b p.1 q.1 • v else 0) +
      (if p = q then (⟨E a b v, hV a b hab v v.2⟩ : V) else 0) := by sorry
