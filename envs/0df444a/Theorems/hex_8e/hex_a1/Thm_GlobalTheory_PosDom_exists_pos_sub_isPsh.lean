-- Prove2me | Theorems.hex_8e.hex_a1.Thm_GlobalTheory_PosDom_exists_pos_sub_isPsh
-- name    : GlobalTheory.PosDom.exists_pos_sub_isPsh
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:11:49.182704+00:00
-- url     : https://prove2.me/theorems/8ea10f4d-0515-46b7-a965-f57c976a9774
-- title:
--   Pos Dom: exists pos sub is Psh
-- statement:
--   The Pos Dom construction uses the exists pos sub is Psh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialMinusSmallMultiplePsh.lean#L96-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialMinusSmallMultiplePsh.lean#L96-L177

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.PosDom.exists_pos_sub_isPsh {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (P Ω : LocPot X) (hP : IsPotential A P) (hpos : IsPosPot A P)
    (hΩ : IsPotential A Ω) : ∃ k : ℝ, 0 < k ∧ IsPsh A (P + Ω.rsmul (-k)) := by sorry
