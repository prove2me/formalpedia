-- Prove2me | Theorems.hex_6c.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_coefE_Am_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.coefE_Am_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:55:42.744571+00:00
-- url     : https://prove2.me/theorems/6c28766a-bb12-5afb-af6b-58b031a27f51
-- title:
--   DS: coef E Am mul
-- statement:
--   The DS construction uses the coef E Am mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/CoefETensGrpMul.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/CoefETensGrpMul.lean#L18-L20

import Definitions.hex_d7.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefDTensActPow
import Definitions.hex_c1.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefETensGrpMul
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
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.coefE_Am_mul (dual : Bool) (g h : Matrix (Fin n) (Fin n) ℂ) :
    coefAm dual (g * h) = coefAm dual g * coefAm dual h := by sorry
