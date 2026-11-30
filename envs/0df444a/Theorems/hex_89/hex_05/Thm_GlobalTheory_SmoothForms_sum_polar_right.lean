-- Prove2me | Theorems.hex_89.hex_05.Thm_GlobalTheory_SmoothForms_sum_polar_right
-- name    : GlobalTheory.SmoothForms.sum_polar_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T20:18:34.673571+00:00
-- url     : https://prove2.me/theorems/89056fd6-1eb1-48d2-946f-bce836c69134
-- title:
--   Smooth Forms: sum polar right
-- statement:
--   The Smooth Forms construction uses the sum polar right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CommutatorGlGeneratorTensorWordMapMatrixUnits.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CommutatorGlGeneratorTensorWordMapMatrixUnits.lean#L41-L54

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLieDataCircle
import Definitions.hex_92.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommutatorGlGeneratorTensorWordMapMatrixUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmoothForms NumberField Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SmoothForms

theorem GlobalTheory.SmoothForms.sum_polar_right {A : Type} [AddCommGroup A] [Module ℂ A] {n d : ℕ} (a b : Fin n) (K : Fin d → Fin n)
    (g : (Fin d → Fin n) → A) :
    ∑ J, polar n d a b K J • g J = ∑ p, if K p = a then g (Function.update K p b) else 0 := by sorry
