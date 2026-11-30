-- Prove2me | Theorems.hex_a7.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_re_inner_casimirK_layer_le
-- name    : ReciprocityTheory.ChartRestriction.DS.re_inner_casimirK_layer_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:33.6308+00:00
-- url     : https://prove2.me/theorems/a7b899fe-f815-4a9c-a5a2-4ddfec836e50
-- title:
--   DS: re inner casimir K layer le
-- statement:
--   The DS construction uses the re inner casimir K layer le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/CasimirGapAtNoncompactWeight.lean#L129-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/CasimirGapAtNoncompactWeight.lean#L129-L138

import Definitions.hex_5d.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBound
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {V : Submodule ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.re_inner_casimirK_layer_le (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (k : ℕ) {x : M} (hx : x ∈ layer ε E V k) :
    RCLike.re (inner ℂ (casimirK ε E x) x) ≤
      ((√(nsq (lowK ε lam + rhoC ε)) + √2 * k) ^ 2 - nsq (rhoC ε)) * ‖x‖ ^ 2 := by sorry
