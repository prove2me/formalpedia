-- Prove2me | Theorems.hex_54.hex_20.Thm_GlobalTheory_LogResInt_hasHoloImm_of_finite_closed_cover
-- name    : GlobalTheory.LogResInt.hasHoloImm_of_finite_closed_cover
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:42.855894+00:00
-- url     : https://prove2.me/theorems/5420f7ff-958b-4642-93fe-1ad96b0447c2
-- title:
--   Log Res Int: has Holo Imm of finite closed cover
-- statement:
--   The Log Res Int construction uses the has Holo Imm of finite closed cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHoloImmOfFiniteClosedCover.lean#L9-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHoloImmOfFiniteClosedCover.lean#L9-L50

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHoloImmOfFiniteClosedCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogResInt
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section

theorem GlobalTheory.LogResInt.hasHoloImm_of_finite_closed_cover {d : ℕ} {X : Type} [TopologicalSpace X]
    {A : FinHolAtlas d X} {F : Set (Set X)} (hF : F.Finite)
    (hcl : ∀ C ∈ F, IsClosed C) {R : Set X} {k : ℕ} (h : HasHoloImm A (⋃₀ F ∩ R) k) :
    ∃ C ∈ F, HasHoloImm A (C ∩ R) k := by sorry
