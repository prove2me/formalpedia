-- Prove2me | Theorems.hex_98.hex_6d.Thm_SheetDecomposition_joinPt_ne
-- name    : SheetDecomposition.joinPt_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:59.936135+00:00
-- url     : https://prove2.me/theorems/986d8b33-9067-56fb-b9c1-499b0713a9a3
-- title:
--   Sheet Decomposition: join Pt ne
-- statement:
--   The Sheet Decomposition construction uses the join Pt ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushVal.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushVal.lean#L62-L65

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

theorem SheetDecomposition.joinPt_ne {y : (Σ b, ι b) → Ω} {y' : (Σ b, ι' b) → Ω} (h : ∀ b, ∃ i, y ⟨b, i⟩ ≠ 0) (h' : ∀ b, ∃ i, y' ⟨b, i⟩ ≠ 0) :
    ∀ b, ∃ i, joinPt y y' ⟨b, i⟩ ≠ 0
  := by sorry
