-- Prove2me | Theorems.hex_6c.hex_33.Thm_GlobalTheory_LogResInt_jointSNC_vanish
-- name    : GlobalTheory.LogResInt.jointSNC_vanish
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:44:40.308185+00:00
-- url     : https://prove2.me/theorems/6c339258-d095-49e4-9ef8-0ef5005c7b88
-- title:
--   Log Res Int: joint SNC vanish
-- statement:
--   The Log Res Int construction uses the joint SNC vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHoloImmOfFiniteClosedCover.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHoloImmOfFiniteClosedCover.lean#L52-L62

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

theorem GlobalTheory.LogResInt.jointSNC_vanish {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : FinHolAtlas n Y} {μ : Y → X} {q r : ℕ} {L : Fin q → LocPot X} {t : Fin q → X → X → ℂ}
    {W : Fin r → Set Y} {e : Fin q → Fin r → ℕ} (hsnc : IsJointSNC B μ L t W e) {k : Fin r}
    {i : Fin q} (hik : 1 ≤ e i k) {w : Y} (hw : w ∈ W k) : t i (μ w) (μ w) = 0 := by sorry
