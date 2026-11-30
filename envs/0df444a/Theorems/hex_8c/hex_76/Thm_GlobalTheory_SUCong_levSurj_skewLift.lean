-- Prove2me | Theorems.hex_8c.hex_76.Thm_GlobalTheory_SUCong_levSurj_skewLift
-- name    : GlobalTheory.SUCong.levSurj_skewLift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:43.733301+00:00
-- url     : https://prove2.me/theorems/8c76b8a7-b6be-5da4-8f92-d5e90441e661
-- title:
--   SUCong: lev Surj skew Lift
-- statement:
--   The SUCong construction uses the lev Surj skew Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L39-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L39-L59

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElementStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVectorStatement
import Definitions.hex_b0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDetStatement
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong

theorem GlobalTheory.SUCong.levSurj_skewLift : ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (τ : R →+* R)
    (H H' X₀ N : Matrix n n R) (p w t : R), (∀ a, τ (τ a) = a) → w + τ w = 1 → Formalism.UG.cT τ H = H →
    H * H' = 1 → Formalism.UG.cT τ X₀ * H + H * X₀ = p • N → X₀.trace = p * t →
    ∃ X D : Matrix n n R, X = X₀ + p • D ∧ Formalism.UG.cT τ X * H + H * X = 0 := by sorry
