-- Prove2me | Theorems.hex_c8.hex_1c.Thm_SheetDecomposition_vsup_ne_zero
-- name    : SheetDecomposition.vsup_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:14.99503+00:00
-- url     : https://prove2.me/theorems/c81c41fd-9617-5f15-8c31-ac8c3ff889ba
-- title:
--   Sheet Decomposition: vsup ne zero
-- statement:
--   The Sheet Decomposition construction uses the vsup ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushVal.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushVal.lean#L13-L20

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_36.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI.I4
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {K'' : Type} [Fintype K''] {ι'' : K'' → Type}
  [∀ b, Fintype (ι'' b)]

theorem SheetDecomposition.vsup_ne_zero (O : ValuationSubring Ω) {y : (Σ b, ι b) → Ω} {b : K} (h : ∃ i, y ⟨b, i⟩ ≠ 0) :
    (Finset.univ.sup fun i => O.valuation (y ⟨b, i⟩)) ≠ 0 := by sorry
